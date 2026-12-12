/* Run a command and print the user-space instructions it retired and its user
   CPU time: "instructions usec". perf(1) is not installed on the benchmark host;
   this uses perf_event_open directly, which needs perf_event_paranoid <= 2. */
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

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: icount CMD [ARGS...]\n"); return 2; }
  struct perf_event_attr pe;
  memset(&pe, 0, sizeof pe);
  pe.type = PERF_TYPE_HARDWARE;
  pe.size = sizeof pe;
  pe.config = PERF_COUNT_HW_INSTRUCTIONS;
  pe.disabled = 1;
  pe.exclude_kernel = 1;
  pe.exclude_hv = 1;
  pe.enable_on_exec = 1;
  pe.inherit = 1;
  int go[2];
  if (pipe(go)) return 2;
  pid_t child = fork();
  if (child == 0) {
    char c;
    close(go[1]);
    if (read(go[0], &c, 1) != 1) _exit(127);
    execvp(argv[1], argv + 1);
    _exit(127);
  }
  close(go[0]);
  int fd = syscall(SYS_perf_event_open, &pe, child, -1, -1, 0);
  if (fd < 0) { perror("perf_event_open"); kill(child, 9); return 2; }
  if (write(go[1], "x", 1) != 1) return 2;
  int status;
  struct rusage ru;
  wait4(child, &status, 0, &ru);
  uint64_t count = 0;
  if (read(fd, &count, sizeof count) != sizeof count) return 2;
  fprintf(stderr, "%llu %ld\n", (unsigned long long)count,
          (long)(ru.ru_utime.tv_sec * 1000000L + ru.ru_utime.tv_usec));
  return WIFEXITED(status) ? WEXITSTATUS(status) : 1;
}
