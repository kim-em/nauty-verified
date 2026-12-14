/* Track 3's own routines for the sparse ELF, in its free region: the code track 4's sparse
   schreier.o and naurng.o had at 0x40d730..0x410c85 (never reached: doschreier = 0, see
   track4/STATUS.md's sparse ledger). The region is filled up to 0x410c85 so that the code
   segment, and with it every file offset of the ELF, stays track 4's sparse layout.

   Sparse iteration 0: no routines yet, only the decodable filler. */
	.text
	.p2align 4
	.globl t3s_free
	.type t3s_free,@function
t3s_free:
	.nops 0x410c85 - 0x40d730 - (. - t3s_free), 11
	.size t3s_free, .-t3s_free
	.section	.note.GNU-stack,"",@progbits
