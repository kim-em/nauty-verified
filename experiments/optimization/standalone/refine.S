/* One nauty partition cell, split by a singleton's adjacency row.
   System V: RDI row, RSI labels, EDX first, ECX last (inclusive).
   Return EAX = first non-neighbour. Labels are reordered in place. */
.text
.globl nv_split_cell
.type nv_split_cell,@function
nv_split_cell:
.Lsplit_entry:
    movl %edx, %edx
    movl %ecx, %ecx
.Lsplit_next:
    cmpq %rcx, %rdx
    jg .Lsplit_done
    movl (%rsi,%rdx,4), %eax
    movl %eax, %r8d
    shrl $6, %r8d
    xorl $63, %eax
    movq (%rdi,%r8,8), %r8
    btcq %rax, %r8
    jnc .Lsplit_swap
    incq %rdx
    jmp .Lsplit_next
.Lsplit_swap:
    movl (%rsi,%rcx,4), %r8d
    movl %r8d, (%rsi,%rdx,4)
    xorl $63, %eax
    movl %eax, (%rsi,%rcx,4)
    decq %rcx
    jmp .Lsplit_next
.Lsplit_done:
    movl %edx, %eax
    ret
.size nv_split_cell, .-nv_split_cell
.section .note.GNU-stack,"",@progbits

/* Dense equitable refinement. Same arguments as nauty's refine.
   The caller supplies count[n]. Stack scratch holds the splitter bitmap,
   group starts and a stable redistribution buffer. */
.macro mash value
    xorl $0x6b1d, %r14d
    addl \value, %r14d
    andl $0x7fff, %r14d
.endm
/* Test, insert, or erase position in the active set. Clobbers RAX/RCX/RDX. */
.macro active action, position
    movl \position, %ecx
    movl %ecx, %edx
    shrl $6, %edx
    xorl $63, %ecx
    movq $1, %rax
    shlq %cl, %rax
    \action %rax, (%r13,%rdx,8)
.endm

.text
.globl nv_refine
.type nv_refine,@function
nv_refine:
    pushq %rbp
    movq %rsp, %rbp
    pushq %rbx
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $104, %rsp
    .set nv_g, -48
    .set nv_numcells, -56
    .set nv_counts, -64
    .set nv_level, -68
    .set nv_hint, -72
    .set nv_s1, -76
    .set nv_s2, -80
    .set nv_c1, -84
    .set nv_c2, -88
    .set nv_row, -96
    .set nv_work, -104
    .set nv_bucket, -112
    .set nv_perm, -120
    .set nv_min, -124
    .set nv_max, -128
    .set nv_largest, -132
    .set nv_maxpos, -136
    movq %rdi, nv_g(%rbp)
    movq %rsi, %rbx
    movq %rdx, %r12
    movl %ecx, nv_level(%rbp)
    movq %r8, nv_numcells(%rbp)
    movq %r9, nv_counts(%rbp)
    movq 16(%rbp), %r13
    movl (%r8), %r14d
    movl 40(%rbp), %r15d
    movl $0, nv_hint(%rbp)
    /* Round all dynamic scratch to 16 bytes for the split-cell call. */
    leaq 4(,%r15,4), %rax
    leaq 15(%rax,%r15,4), %rax
    movl 32(%rbp), %ecx
    leaq (%rax,%rcx,8), %rax
    andq $-16, %rax
    subq %rax, %rsp
    movq %rsp, nv_work(%rbp)
    leaq (%rsp,%rcx,8), %rax
    movq %rax, nv_bucket(%rbp)
    leaq 4(%rax,%r15,4), %rax
    movq %rax, nv_perm(%rbp)

.Lrefine_pick:
    movq nv_numcells(%rbp), %rax
    cmpl %r15d, (%rax)
    jae .Lrefine_done
    movl nv_hint(%rbp), %r8d
    movl %r15d, %r9d
.Lrefine_pick_next:
    active testq, %r8d
    jnz .Lrefine_split
    incl %r8d
    cmpl %r15d, %r8d
    jb .Lrefine_pick_advance
    xorl %r8d, %r8d
.Lrefine_pick_advance:
    decl %r9d
    jnz .Lrefine_pick_next
    jmp .Lrefine_done
.Lrefine_split:
    xorq %rax, (%r13,%rdx,8)
    movl %r8d, nv_s1(%rbp)
    movl nv_level(%rbp), %ecx
    movl %r8d, %r9d
.Lrefine_split_end:
    cmpl %ecx, (%r12,%r9,4)
    jle .Lrefine_split_ready
    incl %r9d
    jmp .Lrefine_split_end
.Lrefine_split_ready:
    movl %r9d, nv_s2(%rbp)
    leal (%r8,%r9), %eax
    mash %eax
    cmpl %r8d, %r9d
    jne .Lrefine_workset
    movl (%rbx,%r8,4), %eax
    movl 32(%rbp), %edi
    imulq %rdi, %rax
    movq nv_g(%rbp), %rdx
    leaq (%rdx,%rax,8), %rax
    movq %rax, nv_row(%rbp)
    jmp .Lrefine_walk
.Lrefine_workset:
    movq nv_work(%rbp), %rdi
    movl 32(%rbp), %ecx
    xorl %eax, %eax
.Lrefine_workset_clear:
    movq %rax, -8(%rdi,%rcx,8)
    decl %ecx
    jnz .Lrefine_workset_clear
.Lrefine_workset_mark:
    movl (%rbx,%r8,4), %ecx
    movl %ecx, %edx
    shrl $6, %edx
    xorl $63, %ecx
    movq $1, %rax
    shlq %cl, %rax
    movq nv_work(%rbp), %rdi
    orq %rax, (%rdi,%rdx,8)
    incl %r8d
    cmpl %r9d, %r8d
    jbe .Lrefine_workset_mark
    incl %r9d
    subl nv_s1(%rbp), %r9d
    mash %r9d
.Lrefine_walk:
    movl $0, nv_c1(%rbp)
.Lrefine_cell:
    movl nv_c1(%rbp), %edx
    cmpl %r15d, %edx
    jae .Lrefine_pick
    movl %edx, %ecx
    movl nv_level(%rbp), %eax
.Lrefine_cell_end:
    cmpl %eax, (%r12,%rcx,4)
    jle .Lrefine_cell_ready
    incl %ecx
    jmp .Lrefine_cell_end
.Lrefine_cell_ready:
    movl %ecx, nv_c2(%rbp)
    cmpl %edx, %ecx
    je .Lrefine_advance
    movl nv_s1(%rbp), %eax
    cmpl nv_s2(%rbp), %eax
    jne .Lrefine_nontrivial
    movq nv_row(%rbp), %rdi
    movq %rbx, %rsi
    call .Lsplit_entry
    cmpl nv_c1(%rbp), %eax
    jbe .Lrefine_advance
    cmpl nv_c2(%rbp), %eax
    ja .Lrefine_advance
    movl %eax, %r8d
    leal -1(%rax), %r9d
    movl nv_level(%rbp), %ecx
    movl %ecx, (%r12,%r9,4)
    mash %r9d
    movq nv_numcells(%rbp), %rax
    incl (%rax)
    movl nv_c1(%rbp), %r10d
    active testq, %r10d
    jnz .Lrefine_right
    movl %r9d, %eax
    subl %r10d, %eax
    movl nv_c2(%rbp), %ecx
    subl %r8d, %ecx
    cmpl %ecx, %eax
    jae .Lrefine_right
    active orq, %r10d
    cmpl %r10d, %r9d
    jne .Lrefine_advance
    movl %r10d, nv_hint(%rbp)
    jmp .Lrefine_advance
.Lrefine_right:
    active orq, %r8d
    cmpl nv_c2(%rbp), %r8d
    jne .Lrefine_advance
    movl %r8d, nv_hint(%rbp)
    jmp .Lrefine_advance

.Lrefine_nontrivial:
    movq nv_bucket(%rbp), %rdi
    leal 1(%r15), %ecx
    xorl %eax, %eax
.Lrefine_bucket_clear:
    movl %eax, -4(%rdi,%rcx,4)
    decl %ecx
    jnz .Lrefine_bucket_clear
    movl %r15d, nv_min(%rbp)
    movl $0, nv_max(%rbp)
    movl nv_c1(%rbp), %r8d
.Lrefine_count:
    movl (%rbx,%r8,4), %eax
    movl 32(%rbp), %edi
    imulq %rdi, %rax
    movq nv_g(%rbp), %rdi
    leaq (%rdi,%rax,8), %rdi
    movq nv_work(%rbp), %rsi
    movl 32(%rbp), %ecx
    xorl %r9d, %r9d
.Lrefine_count_word:
    movq (%rdi), %rax
    andq (%rsi), %rax
    /* Kernighan population count using baseline integer instructions. */
.Lrefine_count_bit:
    testq %rax, %rax
    jz .Lrefine_count_next_word
    leaq -1(%rax), %rdx
    andq %rdx, %rax
    incl %r9d
    jmp .Lrefine_count_bit
.Lrefine_count_next_word:
    addq $8, %rdi
    addq $8, %rsi
    decl %ecx
    jnz .Lrefine_count_word
    movq nv_counts(%rbp), %rax
    movl %r9d, (%rax,%r8,4)
    movq nv_bucket(%rbp), %rax
    incl (%rax,%r9,4)
    cmpl nv_min(%rbp), %r9d
    jae .Lrefine_count_max
    movl %r9d, nv_min(%rbp)
.Lrefine_count_max:
    cmpl nv_max(%rbp), %r9d
    jbe .Lrefine_count_next
    movl %r9d, nv_max(%rbp)
.Lrefine_count_next:
    incl %r8d
    cmpl nv_c2(%rbp), %r8d
    jbe .Lrefine_count
    movl nv_min(%rbp), %r8d
    cmpl nv_max(%rbp), %r8d
    jne .Lrefine_groups
    addl nv_c1(%rbp), %r8d
    mash %r8d
    jmp .Lrefine_advance
.Lrefine_groups:
    movl $0, nv_largest(%rbp)
    movl nv_c1(%rbp), %r9d
.Lrefine_group:
    movq nv_bucket(%rbp), %rax
    movl (%rax,%r8,4), %r10d
    testl %r10d, %r10d
    jz .Lrefine_group_next
    movl %r9d, (%rax,%r8,4)
    leal (%r8,%r9), %eax
    mash %eax
    cmpl nv_largest(%rbp), %r10d
    jbe .Lrefine_group_active
    movl %r10d, nv_largest(%rbp)
    movl %r9d, nv_maxpos(%rbp)
.Lrefine_group_active:
    cmpl nv_c1(%rbp), %r9d
    je .Lrefine_group_boundary
    active orq, %r9d
    movq nv_numcells(%rbp), %rax
    incl (%rax)
    cmpl $1, %r10d
    jne .Lrefine_group_boundary
    movl %r9d, nv_hint(%rbp)
.Lrefine_group_boundary:
    addl %r10d, %r9d
    cmpl nv_c2(%rbp), %r9d
    ja .Lrefine_group_next
    movl nv_level(%rbp), %eax
    movl %eax, -4(%r12,%r9,4)
.Lrefine_group_next:
    incl %r8d
    cmpl nv_max(%rbp), %r8d
    jbe .Lrefine_group
    movl nv_c1(%rbp), %r8d
    movq nv_counts(%rbp), %rdi
    movq nv_bucket(%rbp), %rsi
    movq nv_perm(%rbp), %rdx
.Lrefine_place:
    movl (%rdi,%r8,4), %eax
    movl (%rsi,%rax,4), %ecx
    incl (%rsi,%rax,4)
    movl (%rbx,%r8,4), %eax
    movl %eax, (%rdx,%rcx,4)
    incl %r8d
    cmpl nv_c2(%rbp), %r8d
    jbe .Lrefine_place
    movl nv_c1(%rbp), %r8d
.Lrefine_copy_back:
    movl (%rdx,%r8,4), %eax
    movl %eax, (%rbx,%r8,4)
    incl %r8d
    cmpl nv_c2(%rbp), %r8d
    jbe .Lrefine_copy_back
    movl nv_c1(%rbp), %r8d
    active testq, %r8d
    jnz .Lrefine_advance
    active orq, %r8d
    active xorq, nv_maxpos(%rbp)
.Lrefine_advance:
    movl nv_c2(%rbp), %eax
    incl %eax
    movl %eax, nv_c1(%rbp)
    jmp .Lrefine_cell
.Lrefine_done:
    movq nv_numcells(%rbp), %rax
    mash (%rax)
    cmpl $0x7fff, %r14d
    jne .Lrefine_code
    xorl %r14d, %r14d
.Lrefine_code:
    movq 24(%rbp), %rax
    movl %r14d, (%rax)
    leaq -40(%rbp), %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbx
    popq %rbp
    ret
.size nv_refine, .-nv_refine
