# Kraken census of the track-4 ELFs (Kraken 7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21)

## dense

sha256 `99bb6608b065dc49b72ea6d215199816618294cf50202bc008aed8b3edca1408`; 12119 instructions, 243 not accepted by Kraken (38 mnemonic/operand shapes).

| mnemonic, operands | count | functions (count) | example |
|---|---:|---|---|
| `cltq` | 101 | writeperm (43), itos (13), refine (8), othernode0 (6), nauty (3), sortparallel (3), permset (3), fmptn (3), pruneset (3), maketargetcell (2), targetcell (2), getorbits (2), getorbitsmin (2), main (1), nv_write (1), breakout (1), fmperm (1), doref (1), isautom (1), refine1 (1), filterschreier.constprop.0 (1) | `cltq` |
| `syscall` | 23 | nv_read (8), exit (3), nv_start (3), nv_write (2), malloc (1), calloc (1), fprintf (1), fwrite (1), putc (1), fputc (1), gettimeofday (1) | `syscall` |
| `pxor xmm,xmm` | 20 | grouporder (4), firstpathnode0 (2), nauty (2), addpermutation (2), pruneset (2), ran_init_time (2), calloc (1), extra_level (1), targetcell (1), newgroup (1), getorbits (1), getorbitsmin (1) | `pxor	%xmm0, %xmm0` |
| `movsd xmm,mem` | 9 | grouporder (5), firstpathnode0 (2), extra_level (2) | `movsd	%xmm0, (%rax)` |
| `movsd mem,xmm` | 8 | grouporder (3), ran_init_time (2), firstpathnode0 (1), extra_level (1), writegroupsize (1) | `movsd	30114(%rip), %xmm1` |
| `comisd xmm,xmm` | 8 | writegroupsize (2), grouporder (2), ran_init_time (2), firstpathnode0 (1), extra_level (1) | `comisd	%xmm1, %xmm0` |
| `movd xmm,reg` | 7 | fmptn (4), doref (2), grouporder (1) | `movd	%xmm0, %eax` |
| `mulsd mem,xmm` | 5 | ran_init_time (2), firstpathnode0 (1), extra_level (1), grouporder (1) | `mulsd	(%rax), %xmm0` |
| `divsd xmm,xmm` | 5 | grouporder (2), firstpathnode0 (1), extra_level (1), writegroupsize (1) | `divsd	%xmm1, %xmm0` |
| `movd reg,xmm` | 5 | sortparallel (4), grouporder (1) | `movd	%edx, %xmm6` |
| `cvtsi2sd reg,xmm` | 4 | grouporder (2), firstpathnode0 (1), extra_level (1) | `cvtsi2sd	%eax, %xmm0` |
| `movd mem,xmm` | 4 | fmptn (2), doref (2) | `movd	(%rbx,%rax,4), %xmm0` |
| `por xmm,xmm` | 4 | targetcell (4) | `por	%xmm0, %xmm2` |
| `psrldq imm,xmm` | 4 | targetcell (2), grouporder (2) | `psrldq	$4, %xmm0` |
| `movq reg,xmm` | 3 | addpermutation (2), memset (1) | `movq	%r12, %xmm0` |
| `pand xmm,xmm` | 3 | shortprune (1), longprune (1), targetcell (1) | `pand	%xmm1, %xmm0` |
| `movddup xmm,xmm` | 2 | memset (1), addpermutation (1) | `movddup	%xmm1, %xmm0` |
| `cltd` | 2 | nauty (1), filterschreier.constprop.0 (1) | `cltd` |
| `movq xmm,mem` | 2 | sortparallel (2) | `movq	%xmm0, (%rax)` |
| `addsd mem,xmm` | 2 | writegroupsize (1), ran_init_time (1) | `addsd	30072(%rip), %xmm0` |
| `pabsd mem,xmm` | 2 | doref (2) | `pabsd	32(%rsp), %xmm0` |
| `movq xmm,reg` | 2 | targetcell (2) | `movq	%xmm2, %rsi` |
| `cvtsi2sdq mem,xmm` | 2 | ran_init_time (2) | `cvtsi2sdq	(%rsp), %xmm1` |
| `cvttsd2si xmm,reg` | 2 | ran_init_time (2) | `cvttsd2si	%xmm0, %r11` |
| `hlt` | 1 | _start (1) | `hlt` |
| `cwtl` | 1 | othernode0 (1) | `cwtl` |
| `btsq imm,mem` | 1 | nauty (1) | `btsq	$63, (%r12)` |
| `movq mem,xmm` | 1 | nauty (1) | `movq	178640(%rip), %xmm0` |
| `pinsrq imm,mem,xmm` | 1 | nauty (1) | `pinsrq	$1, 178621(%rip), %xmm0` |
| `pminsd xmm,xmm` | 1 | fmptn (1) | `pminsd	%xmm1, %xmm0` |
| `pandn xmm,xmm` | 1 | targetcell (1) | `pandn	%xmm1, %xmm0` |
| `pinsrq imm,reg,xmm` | 1 | addpermutation (1) | `pinsrq	$1, %rax, %xmm0` |
| `pcmpeqd xmm,xmm` | 1 | grouporder (1) | `pcmpeqd	%xmm3, %xmm0` |
| `psubd xmm,xmm` | 1 | grouporder (1) | `psubd	%xmm0, %xmm1` |
| `mulsd xmm,xmm` | 1 | grouporder (1) | `mulsd	%xmm0, %xmm2` |
| `addsd xmm,xmm` | 1 | ran_init_time (1) | `addsd	%xmm1, %xmm0` |
| `comisd mem,xmm` | 1 | ran_init_time (1) | `comisd	3133(%rip), %xmm0` |
| `subsd xmm,xmm` | 1 | ran_init_time (1) | `subsd	%xmm1, %xmm0` |

Indirect branches (accepted once the AT&T `*` is dropped): othernode0 (9), nauty (7), firstpathnode0 (6), doref (3), extra_autom (1), extra_level (1), maketargetcell (1), filterschreier.constprop.0 (1)


## sparse

sha256 `867f7cd0d0fe08fe3f8322e8a93811d0bee94fec27d85ade2842ff2031e78875`; 16209 instructions, 277 not accepted by Kraken (41 mnemonic/operand shapes).

| mnemonic, operands | count | functions (count) | example |
|---|---:|---|---|
| `cltq` | 108 | writeperm (43), itos (13), refine_sg (9), othernode0 (6), nauty (3), sortparallel (3), permset (3), fmptn (3), sortindirect (3), sortweights (3), pruneset (3), main (2), maketargetcell (2), getorbits (2), getorbitsmin (2), nv_write (1), breakout (1), fmperm (1), doref (1), sortints (1), targetcell_sg (1), sg_to_nauty (1), filterschreier.constprop.0 (1) | `cltq` |
| `pxor xmm,xmm` | 23 | grouporder (4), firstpathnode0 (2), nauty (2), copy_sg (2), addpermutation (2), pruneset (2), ran_init_time (2), main (1), calloc (1), extra_level (1), nauty_to_sg (1), newgroup (1), getorbits (1), getorbitsmin (1) | `pxor	%xmm0, %xmm0` |
| `syscall` | 23 | nv_read (8), exit (3), nv_start (3), nv_write (2), malloc (1), calloc (1), fprintf (1), fwrite (1), putc (1), fputc (1), gettimeofday (1) | `syscall` |
| `movd reg,xmm` | 14 | sortparallel (4), sortints (4), sortweights (4), distvals (1), grouporder (1) | `movd	%eax, %xmm5` |
| `movsd xmm,mem` | 9 | grouporder (5), firstpathnode0 (2), extra_level (2) | `movsd	%xmm0, (%rax)` |
| `movsd mem,xmm` | 8 | grouporder (3), ran_init_time (2), firstpathnode0 (1), extra_level (1), writegroupsize (1) | `movsd	46130(%rip), %xmm1` |
| `comisd xmm,xmm` | 8 | writegroupsize (2), grouporder (2), ran_init_time (2), firstpathnode0 (1), extra_level (1) | `comisd	%xmm1, %xmm0` |
| `movq xmm,mem` | 7 | sortparallel (2), sortints (2), sortweights (2), sortindirect (1) | `movq	%xmm0, (%rax)` |
| `movd xmm,reg` | 7 | fmptn (4), doref (2), grouporder (1) | `movd	%xmm0, %eax` |
| `psubq xmm,xmm` | 6 | copy_sg (6) | `psubq	%xmm3, %xmm0` |
| `mulsd mem,xmm` | 5 | ran_init_time (2), firstpathnode0 (1), extra_level (1), grouporder (1) | `mulsd	(%rax), %xmm0` |
| `divsd xmm,xmm` | 5 | grouporder (2), firstpathnode0 (1), extra_level (1), writegroupsize (1) | `divsd	%xmm1, %xmm0` |
| `cvtsi2sd reg,xmm` | 4 | grouporder (2), firstpathnode0 (1), extra_level (1) | `cvtsi2sd	%eax, %xmm0` |
| `movd mem,xmm` | 4 | fmptn (2), doref (2) | `movd	(%rbx,%rax,4), %xmm0` |
| `psrldq imm,xmm` | 4 | copy_sg (2), grouporder (2) | `psrldq	$4, %xmm0` |
| `movq reg,xmm` | 3 | addpermutation (2), memset (1) | `movq	%r12, %xmm0` |
| `pcmpgtq xmm,xmm` | 3 | copy_sg (3) | `pcmpgtq	%xmm2, %xmm0` |
| `pblendvb xmm,xmm,xmm` | 3 | copy_sg (3) | `pblendvb	%xmm0, %xmm1, %xmm4` |
| `movddup xmm,xmm` | 2 | memset (1), addpermutation (1) | `movddup	%xmm1, %xmm0` |
| `cltd` | 2 | nauty (1), filterschreier.constprop.0 (1) | `cltd` |
| `movq mem,xmm` | 2 | nauty (1), sortindirect (1) | `movq	(%r8), %xmm0` |
| `pand xmm,xmm` | 2 | shortprune (1), longprune (1) | `pand	%xmm1, %xmm0` |
| `addsd mem,xmm` | 2 | writegroupsize (1), ran_init_time (1) | `addsd	3208(%rip), %xmm0` |
| `pabsd mem,xmm` | 2 | doref (2) | `pabsd	32(%rsp), %xmm0` |
| `pmovsxdq xmm,xmm` | 2 | copy_sg (2) | `pmovsxdq	%xmm0, %xmm0` |
| `paddq xmm,xmm` | 2 | copy_sg (2) | `paddq	%xmm0, %xmm1` |
| `cvtsi2sdq mem,xmm` | 2 | ran_init_time (2) | `cvtsi2sdq	(%rsp), %xmm1` |
| `cvttsd2si xmm,reg` | 2 | ran_init_time (2) | `cvttsd2si	%xmm0, %r11` |
| `hlt` | 1 | _start (1) | `hlt` |
| `cwtl` | 1 | othernode0 (1) | `cwtl` |
| `btsq imm,mem` | 1 | nauty (1) | `btsq	$63, (%r12)` |
| `pinsrq imm,mem,xmm` | 1 | nauty (1) | `pinsrq	$1, 194957(%rip), %xmm0` |
| `pminsd xmm,xmm` | 1 | fmptn (1) | `pminsd	%xmm1, %xmm0` |
| `movq xmm,reg` | 1 | copy_sg (1) | `movq	%xmm4, %rsi` |
| `pinsrq imm,reg,xmm` | 1 | addpermutation (1) | `pinsrq	$1, %rax, %xmm0` |
| `pcmpeqd xmm,xmm` | 1 | grouporder (1) | `pcmpeqd	%xmm3, %xmm0` |
| `psubd xmm,xmm` | 1 | grouporder (1) | `psubd	%xmm0, %xmm1` |
| `mulsd xmm,xmm` | 1 | grouporder (1) | `mulsd	%xmm0, %xmm2` |
| `addsd xmm,xmm` | 1 | ran_init_time (1) | `addsd	%xmm1, %xmm0` |
| `comisd mem,xmm` | 1 | ran_init_time (1) | `comisd	3245(%rip), %xmm0` |
| `subsd xmm,xmm` | 1 | ran_init_time (1) | `subsd	%xmm1, %xmm0` |

Indirect branches (accepted once the AT&T `*` is dropped): othernode0 (9), nauty (7), firstpathnode0 (6), doref (3), extra_autom (1), extra_level (1), maketargetcell (1), filterschreier.constprop.0 (1)


