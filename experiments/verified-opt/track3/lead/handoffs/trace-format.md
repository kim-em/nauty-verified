# Refine trace format (P1)

Tool: `~/track3-scratch/p1/rtrace` (source `rtrace.c` beside it, `cc -O2`), a ptrace recorder;
no gdb needed. `~/track3-scratch/p1/runall.sh ELF ENTRY LABEL K J L` traces all 149 dense inputs
into `~/track3-scratch/traces/LABEL/<instance>.trace`.

    rtrace [-e ENTRY] [-K k] [-j j] [-L max] ELF INPUT OUT

The ELF runs with INPUT on stdin (stdout to /dev/null). A breakpoint (int3) sits at ENTRY
(default `0x407d10`, track 4's `refine`). Calls are numbered from 1; calls 1..K are recorded, then
every j-th (K+j, K+2j, ...), at most L records. For a recorded call a temporary breakpoint is put at
the return address `[rsp]` and the outputs are read when it is hit with `rsp = rsp_entry + 8`.
The routine is assumed not re-entrant (refine is a leaf for this purpose).

One record per recorded call, text, whitespace separated, one line each:

    rtrace 1 elf <path> input <path> entry 0x... K .. j .. L ..   (header, once)
    graph n <n> m <M>                     (before the first record, and again if g/n/M change)
    row <M hex words>                     (n lines: row v = words g[v*M .. v*M+M-1])
    call <idx> level <level> numcells <*numcells> m <M> n <n>
    regs <rdi> <rsi> <rdx> <rcx> <r8> <r9> act <[rsp+8]> code <[rsp+16]>   (hex, informative)
    lab <n signed ints>                   (input lab)
    ptn <n signed ints>                   (input ptn; NAUTY_INFINITY = 2000000002)
    active <M hex words>                  (input active set, word 0 first; bit 63 = element 0)
    out numcells <*numcells> code <*code> (at return)
    lab <n ints>
    ptn <n ints>
    active <M hex words>
    end
    ...
    calls <total calls> records <recorded> status <exit status>   (trailer)

`unfinished` before the trailer means a recorded call never returned.
