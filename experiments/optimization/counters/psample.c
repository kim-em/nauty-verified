/* psample OUT CMD [ARGS...]: run CMD, sampling its user-mode instruction pointer every
   PSAMPLE_PERIOD cycles (default 200000) with perf_event_open, and append the sampled
   addresses to OUT, one hex address per line. Works for static ELFs, unlike an LD_PRELOAD
   sampler. With PSAMPLE_MAPS=FILE, copies the child's /proc/PID/maps to FILE about 50 ms
   in, for attributing samples in shared libraries. Needs perf_event_paranoid <= 2. stdin/stdout pass through to CMD. */
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define DATA_PAGES 64

static void drain(struct perf_event_mmap_page *meta, char *data, size_t size, FILE *out) {
  uint64_t head = __atomic_load_n(&meta->data_head, __ATOMIC_ACQUIRE);
  uint64_t tail = meta->data_tail;
  while (tail < head) {
    struct perf_event_header h;
    size_t off = tail % size;
    char buf[64];
    for (size_t i = 0; i < sizeof h; i++) ((char *)&h)[i] = data[(off + i) % size];
    if (h.size > sizeof buf) h.size = sizeof buf; /* not expected for IP samples */
    for (size_t i = 0; i < h.size; i++) buf[i] = data[(off + i) % size];
    if (h.type == PERF_RECORD_SAMPLE) {
      uint64_t ip;
      memcpy(&ip, buf + sizeof h, sizeof ip);
      fprintf(out, "%llx\n", (unsigned long long)ip);
    }
    tail += h.size;
  }
  __atomic_store_n(&meta->data_tail, tail, __ATOMIC_RELEASE);
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: psample OUT CMD [ARGS...]\n"); return 2; }
  FILE *out = fopen(argv[1], "a");
  if (!out) { perror("psample: open"); return 2; }
  const char *per = getenv("PSAMPLE_PERIOD");
  int go[2];
  if (pipe(go)) { perror("pipe"); return 2; }
  pid_t pid = fork();
  if (pid == 0) {
    char c;
    close(go[1]);
    if (read(go[0], &c, 1) != 1) _exit(126);
    execvp(argv[2], argv + 2);
    _exit(127);
  }
  close(go[0]);
  struct perf_event_attr a;
  memset(&a, 0, sizeof a);
  a.size = sizeof a;
  a.type = PERF_TYPE_HARDWARE;
  a.config = PERF_COUNT_HW_CPU_CYCLES;
  a.sample_period = per ? strtoull(per, 0, 10) : 200000;
  a.sample_type = PERF_SAMPLE_IP;
  a.disabled = 1;
  a.enable_on_exec = 1;
  a.exclude_kernel = 1;
  a.exclude_hv = 1;
  a.wakeup_events = 1;
  int fd = syscall(SYS_perf_event_open, &a, pid, -1, -1, 0);
  if (fd < 0) { perror("perf_event_open"); kill(pid, 9); return 2; }
  long pg = sysconf(_SC_PAGESIZE);
  size_t size = DATA_PAGES * pg;
  void *m = mmap(0, size + pg, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
  if (m == MAP_FAILED) { perror("mmap"); kill(pid, 9); return 2; }
  struct perf_event_mmap_page *meta = m;
  char *data = (char *)m + pg;
  if (write(go[1], "x", 1) != 1) { perror("write"); return 2; }
  close(go[1]);
  int status = 0;
  const char *maps = getenv("PSAMPLE_MAPS");
  for (int iter = 0;; iter++) {
    struct pollfd p = {fd, POLLIN, 0};
    poll(&p, 1, 10);
    drain(meta, data, size, out);
    if (maps && iter == 5) { /* the child has exec'd and loaded its libraries by now */
      char src[64], buf[4096];
      snprintf(src, sizeof src, "/proc/%d/maps", (int)pid);
      FILE *i = fopen(src, "r"), *o = fopen(maps, "w");
      size_t k;
      if (i && o) while ((k = fread(buf, 1, sizeof buf, i)) > 0) fwrite(buf, 1, k, o);
      if (i) fclose(i);
      if (o) fclose(o);
    }
    pid_t r = waitpid(pid, &status, WNOHANG);
    if (r == pid) break;
  }
  drain(meta, data, size, out);
  fclose(out);
  if (WIFEXITED(status)) return WEXITSTATUS(status);
  return 128 + WTERMSIG(status);
}
