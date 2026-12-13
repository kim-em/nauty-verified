/* Track 3's own routines, in the free region: the code track 4's schreier.o and naurng.o had
   at 0x4098c0..0x40ce15 (never reached). The region is filled up to 0x40ce15 so that the code
   segment, and with it every file offset of the ELF, stays track 4's. */
	.text
	.p2align 6
	.globl t3_free
	.type t3_free,@function
t3_free:
	ret
	.size t3_free, .-t3_free
	/* filler up to the end of track 4's code segment */
	.nops 0x40ce15 - 0x4098c0 - (. - t3_free), 11
	.section .note.GNU-stack,"",@progbits
