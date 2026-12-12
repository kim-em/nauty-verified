# Kraken extensions for track 4

`setup.sh` checks out Kraken (https://github.com/AeneasVerif/kraken) at the pinned upstream
commit `7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21` into `.lake/kraken`, applies the patch series in
`patches/` with `git am`, and builds it. The proof project (`../proof`) requires that checkout by
path.

The patches are part of track 4's trusted base: they add the x86-64 instructions that occur in
the track-4 ELFs and that Kraken did not model, and the two environment interfaces the process
model needs.

- Semantics of sign extension (`cbw`/`cwde`/`cdqe`, `cwd`/`cdq`/`cqo`), `bts`, `syscall`, SSE
  integer operations (`pxor`, `por`, `pand`, `pandn`, `paddq`, `psubd`, `psubq`, `pcmpeqd`,
  `pcmpgtq`, `pminsd`, `pabsd`, `pblendvb`, `pmovsxdq`, `movddup`, `psrldq`, `pinsrq`, legacy
  `movd`/`movq`) and SSE2 scalar double operations (`movsd`, `addsd`, `subsd`, `mulsd`, `divsd`,
  `comisd`, `cvtsi2sd`, `cvttsd2si`).
- `Effects.syscall`: a `syscall` instruction hands the machine state to the environment, which
  Kraken itself does not model (its own `run` and `Effects.All` treat it as a fault).
- `MachineData.rom`: read-only memory. Loads that miss the data memory read it; stores to it
  fault.
- Printing, parsing and delaboration of the new instructions, and AT&T `*` indirect branch
  targets, with tests in Kraken's style.

The patches are written to be upstreamable: one commit per family, in Kraken's style, with
tests. They were written by an AI agent (Claude) and reviewed only by the track-4 tests; they
have not been reviewed by Kraken's maintainers.
