/* ucount: run a command with stdin/stdout inherited and print its user-mode
   instructions retired, cycles and user CPU time on stderr as
   "ucount <instructions> <cycles> <user_us>". perf_event_open, user mode only
   (works with perf_event_paranoid <= 2); the counters follow the child from exec. */
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

static int open_counter(pid_t pid, uint64_t config) {
  struct perf_event_attr a;
  memset(&a, 0, sizeof a);
  a.size = sizeof a;
  a.type = PERF_TYPE_HARDWARE;
  a.config = config;
  a.disabled = 1;
  a.enable_on_exec = 1;
  a.exclude_kernel = 1;
  a.exclude_hv = 1;
  a.inherit = 1;
  int fd = syscall(SYS_perf_event_open, &a, pid, -1, -1, 0);
  if (fd < 0) { perror("perf_event_open"); exit(2); }
  return fd;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: ucount cmd args...\n"); return 2; }
  int go[2];
  if (pipe(go)) return 2;
  pid_t pid = fork();
  if (pid == 0) {
    char c;
    close(go[1]);
    if (read(go[0], &c, 1) != 1) _exit(127);
    execvp(argv[1], argv + 1);
    _exit(127);
  }
  close(go[0]);
  int fi = open_counter(pid, PERF_COUNT_HW_INSTRUCTIONS);
  int fc = open_counter(pid, PERF_COUNT_HW_CPU_CYCLES);
  if (write(go[1], "x", 1) != 1) return 2;
  close(go[1]);
  int st;
  struct rusage ru;
  if (wait4(pid, &st, 0, &ru) < 0) return 2;
  uint64_t ins = 0, cyc = 0;
  if (read(fi, &ins, sizeof ins) != sizeof ins || read(fc, &cyc, sizeof cyc) != sizeof cyc) return 2;
  fprintf(stderr, "ucount %llu %llu %lld\n", (unsigned long long)ins, (unsigned long long)cyc,
          (long long)ru.ru_utime.tv_sec * 1000000 + ru.ru_utime.tv_usec);
  return WIFEXITED(st) ? WEXITSTATUS(st) : 128;
}
