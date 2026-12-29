#include "translation.h"
#include "primitives.h"
#include "kernel.h"
#include "info.h"
#include <errno.h>
#include <stdio.h>
#include <stdarg.h>
#include <stdlib.h>
#include <unistd.h>
#include <fcntl.h>
#include <string.h>
#include <os/log.h>
#include <sys/time.h>
#include <pthread.h>

struct tt_level arm_tt_level[4];

static char gDiagLogPath[512] = {0};
static int gDiagFd = -1;
static pthread_mutex_t gDiagMutex = PTHREAD_MUTEX_INITIALIZER;

static int termdiag_open_fd_locked(void)
{
	if (gDiagFd >= 0) return gDiagFd;
	if (!gDiagLogPath[0]) {
		const char *home = getenv("HOME");
		if (home && home[0]) {
			snprintf(gDiagLogPath, sizeof(gDiagLogPath), "%s/Documents/terminus_diag.log", home);
		}
	}
	if (!gDiagLogPath[0]) return -1;
	gDiagFd = open(gDiagLogPath, O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC, 0644);
	if (gDiagFd < 0) {
		int err = errno;
		os_log(OS_LOG_DEFAULT, "[TERMDIAG] open FAILED errno=%d path=%{public}s", err, gDiagLogPath);
	}
	return gDiagFd;
}

// Keep a durable descriptor open across lines (fall back to reopening if the
// descriptor was closed or reused elsewhere, e.g. during socket setup).
static void termdiag_write_line(const char *line)
{
	pthread_mutex_lock(&gDiagMutex);
	int savedErrno = errno;
	int fd = termdiag_open_fd_locked();
	if (fd < 0) {
		pthread_mutex_unlock(&gDiagMutex);
		errno = savedErrno;
		return;
	}
	for (int attempt = 0; attempt < 2; attempt++) {
		const char *p = line;
		size_t left = strlen(line);
		int werr = 0;
		while (left > 0) {
			ssize_t n = write(fd, p, left);
			if (n < 0 && errno == EINTR) continue;
			if (n <= 0) {
				werr = n < 0 ? errno : EIO;
				break;
			}
			p += n;
			left -= (size_t)n;
		}
		if (werr == 0) {
			if (fsync(fd) != 0 && errno != EINVAL && errno != ENOTSUP) {
				os_log(OS_LOG_DEFAULT, "[TERMDIAG] fsync failed errno=%d fd=%d", errno, fd);
			}
			break;
		}
		os_log(OS_LOG_DEFAULT, "[TERMDIAG] write FAILED errno=%d fd=%d path=%{public}s",
			werr, fd, gDiagLogPath);
		close(fd);
		gDiagFd = -1;
		fd = termdiag_open_fd_locked();
		if (fd < 0) break;
	}
	pthread_mutex_unlock(&gDiagMutex);
	errno = savedErrno;
}

void termdiag_set_path(const char *path)
{
	int savedErrno = errno;
	if (!path || !path[0]) {
		errno = savedErrno;
		return;
	}
	pthread_mutex_lock(&gDiagMutex);
	if (gDiagFd >= 0) {
		close(gDiagFd);
		gDiagFd = -1;
	}
	snprintf(gDiagLogPath, sizeof(gDiagLogPath), "%s", path);
	termdiag_open_fd_locked();
	pthread_mutex_unlock(&gDiagMutex);

	struct timeval tv;
	gettimeofday(&tv, NULL);
	char line[700];
	int n = snprintf(line, sizeof(line),
		"[TERMDIAG] %lld.%06d path_set path=%s pid=%d\n",
		(long long)tv.tv_sec, (int)tv.tv_usec, gDiagLogPath, getpid());
	if (n > 0) termdiag_write_line(line);
	printf("[TERMDIAG] path_set path=%s pid=%d\n", gDiagLogPath, getpid());
	fflush(stdout);
	os_log(OS_LOG_DEFAULT, "[TERMDIAG] path_set path=%{public}s pid=%d",
		gDiagLogPath, getpid());
	errno = savedErrno;
}

void termdiag(const char *fmt, ...)
{
	int savedErrno = errno;
	char buf[1200];
	va_list ap;
	va_start(ap, fmt);
	vsnprintf(buf, sizeof(buf), fmt, ap);
	va_end(ap);

	struct timeval tv;
	gettimeofday(&tv, NULL);

	printf("[TERMDIAG] %lld.%06d %s\n", (long long)tv.tv_sec, (int)tv.tv_usec, buf);
	fflush(stdout);
	os_log(OS_LOG_DEFAULT, "[TERMDIAG] %{public}s", buf);

	// Prefer the explicit app Documents path set by exploit_init (via
	// NSSearchPathForDirectoriesInDomains), because HOME changes after
	// elevatePrivileges and container UUIDs can change across reinstalls.
	char line[1400];
	int n = snprintf(line, sizeof(line), "[TERMDIAG] %lld.%06d %s\n",
		(long long)tv.tv_sec, (int)tv.tv_usec, buf);
	if (n > 0) termdiag_write_line(line);
	errno = savedErrno;
}

// Address translation physical <-> virtual

#define TERM_PAPT_MAX 64
struct sptm_papt_entry {
	uint64_t paddr_start;
	uint64_t papt_start;
	uint64_t num_mappings;
};

uint64_t sptm_phystokv(uint64_t pa)
{
	static int logCount = 0;

	uint64_t symRanges = ksymbol(libsptm_papt_ranges);
	uint64_t symN = ksymbol(libsptm_n_papt_ranges);
	uint64_t rawRanges = symRanges ? kread64(symRanges) : 0;
	uint64_t papt_table = symRanges ? kread_ptr(symRanges) : 0;
	uint64_t rawN = symN ? kread64(symN) : 0;
	uint64_t normN = symN ? kread_ptr(symN) : 0;
	uint64_t papt_table_n = rawN ? kread32(rawN) : 0;
	uint64_t papt_table_n_norm = normN ? kread32(normN) : 0;

	if (papt_table_n == 0 || papt_table_n > TERM_PAPT_MAX) {
		if (logCount < 20) {
			termdiag("sptm_phystokv BAD COUNT pa=%#llx symRanges=%#llx rawRanges=%#llx normRanges=%#llx symN=%#llx rawN=%#llx normN=%#llx count=%llu countNorm=%llu",
				pa, symRanges, rawRanges, papt_table, symN, rawN, normN, papt_table_n, papt_table_n_norm);
			logCount++;
		}
		return 0;
	}

	struct sptm_papt_entry sptm_papt_table[TERM_PAPT_MAX];
	memset(sptm_papt_table, 0, sizeof(sptm_papt_table));
	if (papt_table) {
		kreadbuf(papt_table, &sptm_papt_table[0], papt_table_n * sizeof(struct sptm_papt_entry));
	}

	for (uint64_t i = 0; i < papt_table_n; i++) {
		struct sptm_papt_entry *curEntry = &sptm_papt_table[i];

		uint64_t len = curEntry->num_mappings * vm_real_kernel_page_size;
		if ((pa >= curEntry->paddr_start) && (pa < (curEntry->paddr_start + len))) {
			uint64_t res = pa - curEntry->paddr_start + curEntry->papt_start;
			if (logCount++ < 60) {
				termdiag("sptm_phystokv HIT pa=%#llx idx=%llu table=%#llx(raw=%#llx) n=%llu entry={pa=%#llx va=%#llx mappings=%llu len=%#llx} -> %#llx",
					pa, i, papt_table, rawRanges, papt_table_n,
					curEntry->paddr_start, curEntry->papt_start, curEntry->num_mappings, len, res);
			}
			return res;
		}
	}

	if (logCount++ < 60) {
		termdiag("sptm_phystokv MISS pa=%#llx idx=table=%#llx n=%llu e0={%#llx,%#llx,%llu} e1={%#llx,%#llx,%llu}",
			pa, papt_table, papt_table_n,
			sptm_papt_table[0].paddr_start, sptm_papt_table[0].papt_start, sptm_papt_table[0].num_mappings,
			papt_table_n > 1 ? sptm_papt_table[1].paddr_start : 0,
			papt_table_n > 1 ? sptm_papt_table[1].papt_start : 0,
			papt_table_n > 1 ? sptm_papt_table[1].num_mappings : 0);
	}

	return 0;
}

#define PTOV_TABLE_SIZE 8
uint64_t phystokv(uint64_t pa)
{
	if (ksymbol(ptov_table)) {
		struct ptov_table_entry {
			uint64_t pa;
			uint64_t va;
			uint64_t len;
		} ptov_table[PTOV_TABLE_SIZE];
		kreadbuf(ksymbol(ptov_table), &ptov_table[0], sizeof(ptov_table));

		for (uint64_t i = 0; (i < PTOV_TABLE_SIZE) && (ptov_table[i].len != 0); i++) {
			if ((pa >= ptov_table[i].pa) && (pa < (ptov_table[i].pa + ptov_table[i].len))) {
				return pa - ptov_table[i].pa + ptov_table[i].va;
			}
		}

		return pa - kconstant(physBase) + kconstant(virtBase);
	}
	else if (ksymbol(libsptm_papt_ranges)) {
		return sptm_phystokv(pa);
	}

	return 0;
}

uint64_t vtophys_lvl(uint64_t tte_ttep, uint64_t va, uint64_t *leaf_level, uint64_t *leaf_tte_ttep)
{
	errno = 0;
	const uint64_t ROOT_LEVEL = PMAP_TT_L1_LEVEL;
	const uint64_t LEAF_LEVEL = *leaf_level;

	uint64_t pa = 0;

	bool physical = !(bool)(tte_ttep & 0xf000000000000000);

	for (uint64_t curLevel = ROOT_LEVEL; curLevel <= LEAF_LEVEL; curLevel++) {
		if (curLevel > PMAP_TT_L3_LEVEL) {
			errno = 1041;
			return 0;
		}

		struct tt_level *lvlp = &arm_tt_level[curLevel];
		uint64_t tteIndex = (va & lvlp->indexMask) >> lvlp->shift;
		uint64_t tteEntry = 0;
		if (physical) {
			uint64_t tte_pa = tte_ttep + (tteIndex * sizeof(uint64_t));
			tteEntry = physread64(tte_pa);
			if (leaf_tte_ttep) *leaf_tte_ttep = tte_pa;
			if (leaf_level) *leaf_level = curLevel;
		}
		else if (gPrimitives.kreadbuf && !physical) {
			uint64_t tte_va = tte_ttep + (tteIndex * sizeof(uint64_t));
			tteEntry = kread64(tte_va);
			if (leaf_tte_ttep) *leaf_tte_ttep = tte_va;
			if (leaf_level) *leaf_level = curLevel;
		}
		else {
			printf("WARNING: Failed %s translation, no function to do it.\n", physical ? "physical" : "virtual");
			errno = 1043;
			return 0;
		}

		if ((tteEntry & lvlp->validMask) != lvlp->validMask) {
			errno = 1042;
			return 0;
		}

		if ((tteEntry & lvlp->typeMask) == lvlp->typeBlock) {
			// Found block mapping, no matter what level we are in, this is the end
			return ((tteEntry & ARM_TTE_PA_MASK & ~lvlp->offMask) | (va & lvlp->offMask));
		}

		if (physical) {
			tte_ttep = tteEntry & ARM_TTE_TABLE_MASK;
		}
		else {
			tte_ttep = phystokv(tteEntry & ARM_TTE_TABLE_MASK);
		}
	}

	// If we end up here, it means we did not find a block mapping
	// In this case, return the last page table address we traversed
	return tte_ttep;
}

uint64_t vtophys(uint64_t tte_ttep, uint64_t va)
{
	uint64_t level = PMAP_TT_L3_LEVEL;
	return vtophys_lvl(tte_ttep, va, &level, NULL);
}

uint64_t kvtophys(uint64_t va)
{
	return vtophys(kconstant(cpuTTEP), va);
}

void termdiag_dump_translation(const char *tag, uint64_t va)
{
	if (!arm_tt_level[3].indexMask) {
		termdiag("%s va=%#llx arm_tt_level not initialized", tag, va);
		return;
	}
	uint64_t root = kconstant(cpuTTEP);
	bool physical = !(root & 0xf000000000000000ULL);
	uint64_t level = PMAP_TT_L3_LEVEL;
	uint64_t leafEntry = 0;
	errno = 0;
	uint64_t pa = vtophys_lvl(root, va, &level, &leafEntry);
	int walkErrno = errno;
	uint64_t pte = 0;
	if (leafEntry) {
		pte = physical ? physread64(leafEntry) : kread64(leafEntry);
	}
	termdiag("%s va=%#llx root=%#llx physRoot=%d pa=%#llx leafLevel=%llu leafEntry=%#llx pte=%#llx ap=%llu valid=%llu type=%llu errno=%d",
		tag, va, root, physical, pa, level, leafEntry, pte,
		(pte >> 6) & 3ULL, pte & 1ULL, (pte >> 1) & 1ULL, walkErrno);

	if (pa) {
		uint64_t frameTableSym = ksymbol(libsptm_frame_table);
		uint64_t frameTable = frameTableSym ? kread64(frameTableSym) : 0;
		if (frameTable) {
			uint64_t pageMask = vm_real_kernel_page_size ? (vm_real_kernel_page_size - 1) : 0x3fffULL;
			uint64_t pagePa = pa & ~pageMask;
			uint64_t paIdx = pa_index(pagePa);
			uint64_t frame = frameTable + (paIdx * 16);
			uint64_t first16 = kread64(frame);
			uint8_t type = kread8(frame + koffsetof(sptm_frame, type));
			uint8_t flevel = kread8(frame + koffsetof(sptm_frame, level));
			uint16_t nested = kread16(frame + koffsetof(sptm_frame, nested_refcnt));
			uint16_t mapping = kread16(frame + koffsetof(sptm_frame, mapping_refcnt));
			termdiag("%s frame pa=%#llx paIdx=%llu frame=%#llx first16=%#llx type=%u level=%u nested=%u mapping=%u",
				tag, pagePa, paIdx, frame, first16, type, flevel, nested, mapping);
		}
	}
}

void libjailbreak_translation_init(void)
{
	termdiag("translation_init ENTER");
	// A9+: Kernel uses 16K pages
	if (vm_real_kernel_page_size == 0x4000) {
		arm_tt_level[0] = (struct tt_level){
			.offMask = ARM_16K_TT_L0_OFFMASK,
			.shift = ARM_16K_TT_L0_SHIFT,
			.indexMask = ARM_16K_TT_L0_INDEX_MASK,
			.validMask = ARM_TTE_VALID,
			.typeMask = ARM_TTE_TYPE_MASK,
			.typeBlock = ARM_TTE_TYPE_BLOCK,
		};
		arm_tt_level[1] = (struct tt_level){
			.offMask = ARM_16K_TT_L1_OFFMASK,
			.shift = ARM_16K_TT_L1_SHIFT,
			.indexMask = kconstant(ARM_TT_L1_INDEX_MASK),
			.validMask = ARM_TTE_VALID,
			.typeMask = ARM_TTE_TYPE_MASK,
			.typeBlock = ARM_TTE_TYPE_BLOCK,
		};
		arm_tt_level[2] = (struct tt_level){
			.offMask = ARM_16K_TT_L2_OFFMASK,
			.shift = ARM_16K_TT_L2_SHIFT,
			.indexMask = ARM_16K_TT_L2_INDEX_MASK,
			.validMask = ARM_TTE_VALID,
			.typeMask = ARM_TTE_TYPE_MASK,
			.typeBlock = ARM_TTE_TYPE_BLOCK,
		};
		arm_tt_level[3] = (struct tt_level){
			.offMask = ARM_16K_TT_L3_OFFMASK,
			.shift = ARM_16K_TT_L3_SHIFT,
			.indexMask = ARM_16K_TT_L3_INDEX_MASK,
			.validMask = ARM_TTE_VALID,
			.typeMask = ARM_TTE_TYPE_MASK,
			.typeBlock = ARM_TTE_TYPE_L3BLOCK,
		};
	}
	// A8: Kernel uses 4k pages
	else if (vm_real_kernel_page_size == 0x1000) {
		arm_tt_level[0] = (struct tt_level){
			.offMask = ARM_4K_TT_L0_OFFMASK,
			.shift = ARM_4K_TT_L0_SHIFT,
			.indexMask = ARM_4K_TT_L0_INDEX_MASK,
			.validMask = ARM_TTE_VALID,
			.typeMask = ARM_TTE_TYPE_MASK,
			.typeBlock = ARM_TTE_TYPE_BLOCK,
		};
		arm_tt_level[1] = (struct tt_level){
			.offMask = ARM_4K_TT_L1_OFFMASK,
			.shift = ARM_4K_TT_L1_SHIFT,
			.indexMask = kconstant(ARM_TT_L1_INDEX_MASK),
			.validMask = ARM_TTE_VALID,
			.typeMask = ARM_TTE_TYPE_MASK,
			.typeBlock = ARM_TTE_TYPE_BLOCK,
		};
		arm_tt_level[2] = (struct tt_level){
			.offMask = ARM_4K_TT_L2_OFFMASK,
			.shift = ARM_4K_TT_L2_SHIFT,
			.indexMask = ARM_4K_TT_L2_INDEX_MASK,
			.validMask = ARM_TTE_VALID,
			.typeMask = ARM_TTE_TYPE_MASK,
			.typeBlock = ARM_TTE_TYPE_BLOCK,
		};
		arm_tt_level[3] = (struct tt_level){
			.offMask = ARM_4K_TT_L3_OFFMASK,
			.shift = ARM_4K_TT_L3_SHIFT,
			.indexMask = ARM_4K_TT_L3_INDEX_MASK,
			.validMask = ARM_TTE_VALID,
			.typeMask = ARM_TTE_TYPE_MASK,
			.typeBlock = ARM_TTE_TYPE_L3BLOCK,
		};
	}

	gPrimitives.phystokv = phystokv;
	gPrimitives.vtophys  = vtophys;

	// ---- Terminus A15 diagnostic dump ----
	uint64_t slide = kconstant(slide);
	uint64_t symPaptRanges = ksymbol(libsptm_papt_ranges);
	uint64_t symNPaptRanges = ksymbol(libsptm_n_papt_ranges);
	uint64_t symPtovTable = ksymbol(ptov_table);
	uint64_t symFrameTable = ksymbol(libsptm_frame_table);
	uint64_t symFrameTypeParams = ksymbol(libsptm_frame_type_params);
	uint64_t symSPTMArgs = ksymbol(SPTMArgs);
	uint64_t symVmFirstPhys = ksymbol(vm_first_phys);
	uint64_t symCpuTtep = ksymbol(cpu_ttep);
	uint64_t symNCompressed = ksymbol_sptm(n_papt_ranges_compressed);
	uint64_t symCompressed = ksymbol_sptm(papt_ranges_compressed);

	termdiag("translation_init page_size=%#llx", (unsigned long long)vm_real_kernel_page_size);
	termdiag("consts slide=%#llx staticBase=%#llx base=%#llx sptmSlide=%#llx sptmBase=%#llx staticSptmBase=%#llx txmSlide=%#llx txmBase=%#llx staticTxmBase=%#llx",
		slide, kconstant(staticBase), kconstant(base), kconstant(sptmSlide), kconstant(sptmBase), kconstant(staticSptmBase),
		kconstant(txmSlide), kconstant(txmBase), kconstant(staticTxmBase));
	termdiag("bootconst virtBase=%#llx physBase=%#llx physSize=%#llx cpuTTEP=%#llx pointer_mask=%#llx T1SZ_BOOT=%llu smrBase=%#llx L1Mask=%#llx PVH_HIGH=%#llx TFRO=%#llx",
		kconstant(virtBase), kconstant(physBase), kconstant(physSize), kconstant(cpuTTEP), kconstant(pointer_mask),
		(unsigned long long)kconstant(T1SZ_BOOT), kconstant(smrBase), kconstant(ARM_TT_L1_INDEX_MASK),
		kconstant(PVH_HIGH_FLAGS), kconstant(TFRO_HARDENED));
	termdiag("syms ptov_table=%#llx libsptm_papt_ranges=%#llx libsptm_n_papt_ranges=%#llx frame_table=%#llx frame_type_params=%#llx SPTMArgs=%#llx vm_first_phys=%#llx cpu_ttep=%#llx",
		symPtovTable, symPaptRanges, symNPaptRanges, symFrameTable, symFrameTypeParams, symSPTMArgs, symVmFirstPhys, symCpuTtep);
	termdiag("sptm_syms n_papt_ranges_compressed=%#llx papt_ranges_compressed=%#llx", symNCompressed, symCompressed);
	termdiag("offsets sptm_frame.type=%u level=%u nested_refcnt=%u mapping_refcnt=%u desc.type=%u desc.struct_size=%u",
		koffsetof(sptm_frame, type), koffsetof(sptm_frame, level), koffsetof(sptm_frame, nested_refcnt), koffsetof(sptm_frame, mapping_refcnt),
		koffsetof(sptm_frame_type_descriptor, type), ksizeof(sptm_frame_type_descriptor));

	if (symPtovTable) {
		uint64_t v = kread64(symPtovTable);
		termdiag("ptov_table(non-SPTM) sym=%#llx first qword=%#llx", symPtovTable, v);
	}
	if (symPaptRanges) {
		uint64_t rawRanges = kread64(symPaptRanges);
		uint64_t normRanges = kread_ptr(symPaptRanges);
		termdiag("papt global sym=%#llx raw=%#llx norm=%#llx", symPaptRanges, rawRanges, normRanges);
		uint64_t abs528 = 0xfffffff007c63528ULL + slide;
		termdiag("known ptov globals enabled=%#llx byte=%u countPtr=%#llx tableRaw=%#llx tableNorm=%#llx",
			abs528, kread8(abs528), kread64(abs528 + 8), kread64(abs528 + 0x10), kread_ptr(abs528 + 0x10));
	}
	if (symNPaptRanges) {
		uint64_t rawN = kread64(symNPaptRanges);
		uint64_t normN = kread_ptr(symNPaptRanges);
		termdiag("npapt global sym=%#llx raw=%#llx norm=%#llx countRawPtr=%u countNormPtr=%u",
			symNPaptRanges, rawN, normN, rawN ? kread32(rawN) : 0, normN ? kread32(normN) : 0);

		uint64_t rawRanges = symPaptRanges ? kread64(symPaptRanges) : 0;
		uint64_t normRanges = symPaptRanges ? kread_ptr(symPaptRanges) : 0;
		uint64_t cnt = rawN ? kread32(rawN) : 0;
		uint64_t tbl = normRanges ? normRanges : rawRanges;
		if (tbl && cnt > 0 && cnt <= TERM_PAPT_MAX) {
			struct sptm_papt_entry entries[TERM_PAPT_MAX];
			memset(entries, 0, sizeof(entries));
			kreadbuf(tbl, entries, cnt * sizeof(struct sptm_papt_entry));
			uint64_t show = cnt < 16 ? cnt : 16;
			for (uint64_t i = 0; i < show; i++) {
				termdiag("papt[%llu] pa=%#llx va=%#llx mappings=%llu span=%#llx",
					i, entries[i].paddr_start, entries[i].papt_start, entries[i].num_mappings,
					entries[i].num_mappings * vm_real_kernel_page_size);
			}
		} else {
			termdiag("papt entries not dumped: tbl=%#llx cnt=%llu", tbl, cnt);
		}
	}
	if (symFrameTable) {
		uint64_t ft = kread64(symFrameTable);
		termdiag("frame_table sym=%#llx raw=%#llx norm=%#llx", symFrameTable, ft, kread_ptr(symFrameTable));
	}
	if (symFrameTypeParams) {
		uint64_t tp = kread64(symFrameTypeParams);
		termdiag("frame_type_params sym=%#llx raw=%#llx norm=%#llx", symFrameTypeParams, tp, kread_ptr(symFrameTypeParams));
		if (tp) {
			uint64_t descSize = ksizeof(sptm_frame_type_descriptor);
			termdiag("frame_type_params stride=%llu typeOff=%u", descSize, koffsetof(sptm_frame_type_descriptor, type));
			for (uint32_t i = 0; i < 8 && descSize > 0 && descSize < 0x100; i++) {
				uint64_t desc = tp + descSize * i;
				uint32_t raw = kread32(desc);
				uint8_t dtype = kread8(desc + koffsetof(sptm_frame_type_descriptor, type));
				uint8_t next = kread8(desc + 2);
				termdiag("frame_type_desc[%u] addr=%#llx raw32=%#x typeByte=%u byte2=%u", i, desc, raw, dtype, next);
			}
		}
	}
	if (symVmFirstPhys) {
		termdiag("vm_first_phys sym=%#llx val=%#llx", symVmFirstPhys, kread64(symVmFirstPhys));
	}
	if (symSPTMArgs) {
		uint64_t args = kread64(symSPTMArgs);
		uint64_t dbg = args ? kread64(args + 0x60) : 0;
		uint64_t sbase = dbg ? kread64(dbg + 0x10) : 0;
		uint64_t tbase = dbg ? kread64(dbg + 0x20) : 0;
		termdiag("SPTMArgs sym=%#llx args=%#llx debugHeader=%#llx sptmBase=%#llx txmBase=%#llx", symSPTMArgs, args, dbg, sbase, tbase);
	}
	if (symNCompressed) {
		termdiag("n_papt_ranges_compressed sym=%#llx val=%u", symNCompressed, kread32(symNCompressed));
	}
	if (symFrameTable && symFrameTypeParams) {
		uint64_t ttep = kconstant(cpuTTEP);
		bool phys = !(ttep & 0xf000000000000000ULL);
		termdiag("cpuTTEP=%#llx treatAsPhysical=%d", ttep, phys);
	}
	termdiag("kcall usesPACBypass=%llu is_kcall_available=%d", jbinfo(usesPACBypass), is_kcall_available());
	termdiag("diag_file=%s/Documents/terminus_diag.log", getenv("HOME") ? getenv("HOME") : "(nohome)");
	termdiag("translation_init DONE phystokv=%p vtophys=%p kread=%p kwrite=%p",
		(void *)gPrimitives.phystokv, (void *)gPrimitives.vtophys,
		(void *)gPrimitives.kreadbuf, (void *)gPrimitives.kwritebuf);
}