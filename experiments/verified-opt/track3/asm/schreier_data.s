	.text
	.section	.rodata.str1.8,"aMS",@progbits,1
	.align 8
.LC0:
	.string	">E malloc failed in newschreier()\n"
	.text
	.section	.rodata.str1.8
	.align 8
.LC1:
	.string	">E malloc failed in newpermnode()\n"
	.text
	.section	.rodata.str1.1,"aMS",@progbits,1
.LC2:
	.string	"filterschreier"
.LC3:
	.string	"applyperm"
	.text
	.section	.rodata
	.align 8
	.align 4
.L87:
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.text
	.section	.rodata.str1.1
.LC6:
	.string	"expandschreier"
	.text
	.section	.rodata.str1.1
.LC7:
	.string	"pruneset"
	.text
	.section	.rodata.str1.1
.LC8:
	.string	"Schreier structure n=%d; "
.LC9:
	.string	" levels=%d (%d used); "
.LC10:
	.string	"gens=%d; "
.LC11:
	.string	"freelists: %d,%d\n"
.LC12:
	.string	"Generators:\n"
	.section	.rodata.str1.8
	.align 8
.LC13:
	.string	"  %03x ref=%lu mk=%d alloc=%d p="
	.section	.rodata.str1.1
.LC14:
	.string	" %d"
.LC15:
	.string	"Levels:\n"
.LC16:
	.string	"fixed=%2d alloc=%d vec="
.LC17:
	.string	" %d=e"
.LC18:
	.string	" %03x"
.LC19:
	.string	"(%d,%d)"
.LC20:
	.string	"^%d"
.LC21:
	.string	" [%d]\n"
.LC22:
	.string	"\n  Orb="
	.text
	.section	.rodata.str1.1
.LC25:
	.string	"grouporder"
	.text
	.section	.rodata.str1.8
	.align 8
.LC27:
	.string	"Error: WORDSIZE mismatch in schreier.c\n"
	.align 8
.LC28:
	.string	"Error: schreier.c version mismatch\n"
	.text
	.data
	.align 4
	.type	schreierfails, @object
	.size	schreierfails, 4
schreierfails:
	.long	10
	.local	permnode_freelist
	.comm	permnode_freelist,8,8
	.local	schreier_freelist
	.comm	schreier_freelist,8,8
	.local	workset2_sz
	.comm	workset2_sz,8,8
	.local	workset2
	.comm	workset2,8,8
	.local	workset_sz
	.comm	workset_sz,8,8
	.local	workset
	.comm	workset,8,8
	.local	workpermB_sz
	.comm	workpermB_sz,8,8
	.local	workpermB
	.comm	workpermB,8,8
	.local	workpermA_sz
	.comm	workpermA_sz,8,8
	.local	workpermA
	.comm	workpermA,8,8
	.local	workperm2_sz
	.comm	workperm2_sz,8,8
	.local	workperm2
	.comm	workperm2,8,8
	.local	workperm_sz
	.comm	workperm_sz,8,8
	.local	workperm
	.comm	workperm,8,8
	.local	id_permnode
	.comm	id_permnode,32,32
	.globl	filtercount
	.bss
	.align 8
	.type	filtercount, @object
	.size	filtercount, 8
filtercount:
	.zero	8
	.globl	multcount
	.align 8
	.type	multcount, @object
	.size	multcount, 8
multcount:
	.zero	8
	.section	.rodata
	.align 32
	.type	bit, @object
	.size	bit, 512
bit:
	.quad	-9223372036854775808
	.quad	4611686018427387904
	.quad	2305843009213693952
	.quad	1152921504606846976
	.quad	576460752303423488
	.quad	288230376151711744
	.quad	144115188075855872
	.quad	72057594037927936
	.quad	36028797018963968
	.quad	18014398509481984
	.quad	9007199254740992
	.quad	4503599627370496
	.quad	2251799813685248
	.quad	1125899906842624
	.quad	562949953421312
	.quad	281474976710656
	.quad	140737488355328
	.quad	70368744177664
	.quad	35184372088832
	.quad	17592186044416
	.quad	8796093022208
	.quad	4398046511104
	.quad	2199023255552
	.quad	1099511627776
	.quad	549755813888
	.quad	274877906944
	.quad	137438953472
	.quad	68719476736
	.quad	34359738368
	.quad	17179869184
	.quad	8589934592
	.quad	4294967296
	.quad	2147483648
	.quad	1073741824
	.quad	536870912
	.quad	268435456
	.quad	134217728
	.quad	67108864
	.quad	33554432
	.quad	16777216
	.quad	8388608
	.quad	4194304
	.quad	2097152
	.quad	1048576
	.quad	524288
	.quad	262144
	.quad	131072
	.quad	65536
	.quad	32768
	.quad	16384
	.quad	8192
	.quad	4096
	.quad	2048
	.quad	1024
	.quad	512
	.quad	256
	.quad	128
	.quad	64
	.quad	32
	.quad	16
	.quad	8
	.quad	4
	.quad	2
	.quad	1
	.section	.rodata.cst16,"aM",@progbits,16
	.align 16
.LC4:
	.long	0
	.long	1
	.long	2
	.long	3
	.align 16
.LC5:
	.long	4
	.long	4
	.long	4
	.long	4
	.section	.rodata.cst8,"aM",@progbits,8
	.align 8
.LC23:
	.long	0
	.long	1072693248
	.align 8
.LC26:
	.long	536870912
	.long	1107468383
	.ident	"GCC: (GNU) 11.5.0 20240719 (Red Hat 11.5.0-5)"
	.section	.note.GNU-stack,"",@progbits
