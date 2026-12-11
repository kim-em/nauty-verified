/* Dense nauty search recursion. See search.h for the policy ABI. */
.text
.set ctx_graph, 0
.set ctx_lab, 8
.set ctx_ptn, 16
.set ctx_active, 24
.set ctx_count, 32
.set ctx_fixed, 40
.set ctx_orbits, 48
.set ctx_policy, 56
.set ctx_n, 64
.set ctx_m, 68
.set ctx_tc_level, 72
.set ctx_digraph, 76
.set ctx_nodes, 80
.set ctx_targets, 88
.set ctx_before, 96
.set ctx_process, 104
.set ctx_child, 112
.set ctx_finish, 120
.set ctx_before_child, 128

/* The public node record begins at frame; private locals follow it. */
.set frame, -112
.set node_target, 0
.set node_level, 8
.set node_cells, 12
.set node_first, 16
.set node_code, 20
.set node_tc, 24
.set node_size, 28
.set node_vertex, 32
.set node_first_vertex, 36
.set node_index, 40
.set node_children, 44
.set node_hint, 48
.set node_return, 52

.macro set_args
    movq %r12, %rdi
    movq %r13, %rsi
.endm

/* Update the MSB-first fixed point set for the current child. */
.macro fixed clear
    movq ctx_fixed(%r12), %rax
    movl node_vertex(%r13), %ecx
    movl %ecx, %edx
    shrl $6, %edx
    xorl $63, %ecx
    andl $63, %ecx
    movq $1, %r8
    shlq %cl, %r8
    .if \clear
    notq %r8
    andq %r8, (%rax,%rdx,8)
    .else
    orq %r8, (%rax,%rdx,8)
    .endif
.endm

.globl nv_firstpathnode
.type nv_firstpathnode,@function
nv_firstpathnode:
    movl $1, %ecx
    jmp .Lnode
.size nv_firstpathnode, .-nv_firstpathnode

.globl nv_othernode
.type nv_othernode,@function
nv_othernode:
    xorl %ecx, %ecx
.Lnode:
    pushq %rbp
    movq %rsp, %rbp
    pushq %r12
    pushq %r13
    subq $96, %rsp
    movq %rdi, %r12
    leaq frame(%rbp), %r13
    movl %esi, node_level(%r13)
    movl %edx, node_cells(%r13)
    movl %ecx, node_first(%r13)
    movl $-1, node_tc(%r13)
    movl $0, node_size(%r13)
    movl $-1, node_vertex(%r13)
    movl $-1, node_first_vertex(%r13)
    movl $0, node_index(%r13)
    movl $0, node_children(%r13)

    movl ctx_m(%r12), %eax
    leaq 15(,%rax,8), %rax
    andq $-16, %rax
    subq %rax, %rsp
    movq %rsp, node_target(%r13)
    movq %rsp, %rdi
    movl ctx_m(%r12), %ecx
    xorl %eax, %eax
    rep stosq

    incq ctx_nodes(%r12)
    movq ctx_graph(%r12), %rdi
    movq ctx_lab(%r12), %rsi
    movq ctx_ptn(%r12), %rdx
    movl node_level(%r13), %ecx
    leaq node_cells(%r13), %r8
    movq ctx_count(%r12), %r9
    movl ctx_n(%r12), %eax
    pushq %rax
    movl ctx_m(%r12), %eax
    pushq %rax
    leaq node_code(%r13), %rax
    pushq %rax
    pushq ctx_active(%r12)
    call nv_refine
    addq $32, %rsp

    movl $-1, %eax
    cmpq $0, ctx_before(%r12)
    je .Lchoose_target
    set_args
    call *ctx_before(%r12)
.Lchoose_target:
    movl %eax, node_hint(%r13)
    cmpl $-2, %eax
    je .Lprocess
    movl node_cells(%r13), %ecx
    cmpl ctx_n(%r12), %ecx
    je .Lprocess

    movq ctx_graph(%r12), %rdi
    movq ctx_lab(%r12), %rsi
    movq ctx_ptn(%r12), %rdx
    movl node_level(%r13), %ecx
    movl ctx_tc_level(%r12), %r8d
    movl ctx_digraph(%r12), %r9d
    subq $8, %rsp
    movl ctx_n(%r12), %eax
    pushq %rax
    movl ctx_m(%r12), %eax
    pushq %rax
    movslq node_hint(%r13), %rax
    pushq %rax
    call nv_targetcell
    addq $32, %rsp

    movl %eax, node_tc(%r13)
    movq ctx_lab(%r12), %r8
    movq ctx_ptn(%r12), %r9
    movq node_target(%r13), %r10
    movl node_level(%r13), %r11d
.Ltarget_vertex:
    movl (%r8,%rax,4), %ecx
    movl %ecx, %edx
    shrl $6, %edx
    xorl $63, %ecx
    andl $63, %ecx
    movq $1, %rdi
    shlq %cl, %rdi
    orq %rdi, (%r10,%rdx,8)
    incl node_size(%r13)
    cmpl %r11d, (%r9,%rax,4)
    jle .Ltarget_ready
    incl %eax
    jmp .Ltarget_vertex
.Ltarget_ready:
    movl node_size(%r13), %eax
    addq %rax, ctx_targets(%r12)

.Lprocess:
    cmpq $0, ctx_process(%r12)
    je .Lafter_process
    set_args
    call *ctx_process(%r12)
    cmpl node_level(%r13), %eax
    jl .Lleave
.Lafter_process:
    cmpl $0, node_size(%r13)
    je .Ldone

.Lnext_vertex:
    movl node_vertex(%r13), %ecx
    incl %ecx
    movl %ecx, %edx
    shrl $6, %edx
    cmpl ctx_m(%r12), %edx
    jae .Ldone
    movq node_target(%r13), %r8
    movq $-1, %rax
    shrq %cl, %rax
    andq (%r8,%rdx,8), %rax
    jnz .Lfound_vertex
.Lnext_word:
    incl %edx
    cmpl ctx_m(%r12), %edx
    jae .Ldone
    movq (%r8,%rdx,8), %rax
    testq %rax, %rax
    jz .Lnext_word
.Lfound_vertex:
    bsrq %rax, %rcx
    xorl $63, %ecx
    shll $6, %edx
    orl %edx, %ecx
    movl %ecx, node_vertex(%r13)
    cmpl $-1, node_first_vertex(%r13)
    jne .Lrepresentative
    movl %ecx, node_first_vertex(%r13)
.Lrepresentative:
    cmpl $0, node_first(%r13)
    je .Ldescend
    movq ctx_orbits(%r12), %rax
    testq %rax, %rax
    jz .Ldescend
    cmpl %ecx, (%rax,%rcx,4)
    jne .Lcount_index

.Ldescend:
    movq ctx_lab(%r12), %rdi
    movq ctx_ptn(%r12), %rsi
    movl node_level(%r13), %edx
    incl %edx
    movl node_tc(%r13), %ecx
    movl node_vertex(%r13), %r8d
    movq ctx_active(%r12), %r9
    subq $8, %rsp
    movl ctx_m(%r12), %eax
    pushq %rax
    call nv_breakout
    addq $16, %rsp

    fixed 0
    incl node_children(%r13)
    cmpq $0, ctx_before_child(%r12)
    je .Lcall_child
    set_args
    call *ctx_before_child(%r12)
.Lcall_child:
    movq %r12, %rdi
    movl node_level(%r13), %esi
    incl %esi
    movl node_cells(%r13), %edx
    incl %edx
    cmpl $0, node_first(%r13)
    je .Ldescend_other
    movl node_vertex(%r13), %eax
    cmpl node_first_vertex(%r13), %eax
    jne .Ldescend_other
    call nv_firstpathnode
    jmp .Lreturned
.Ldescend_other:
    call nv_othernode
.Lreturned:
    movl %eax, node_return(%r13)
    fixed 1
    /* The child hook runs even on backjump so that the policy can update
       first-child globals before the parent return check. */
    cmpq $0, ctx_child(%r12)
    je .Lcheck_backjump
    set_args
    movl node_return(%r13), %edx
    call *ctx_child(%r12)
.Lcheck_backjump:
    movl node_return(%r13), %eax
    cmpl node_level(%r13), %eax
    jl .Lleave
    movq ctx_ptn(%r12), %rdi
    movl node_level(%r13), %esi
    movl ctx_n(%r12), %edx
    movl $2000000002, %ecx
    call nv_recover_ptn

.Lcount_index:
    cmpl $0, node_first(%r13)
    je .Lnext_vertex
    movl node_vertex(%r13), %ecx
    movq ctx_orbits(%r12), %rax
    testq %rax, %rax
    jz .Lcompare_index
    movl (%rax,%rcx,4), %ecx
.Lcompare_index:
    cmpl node_first_vertex(%r13), %ecx
    jne .Lnext_vertex
    incl node_index(%r13)
    jmp .Lnext_vertex

.Ldone:
    cmpq $0, ctx_finish(%r12)
    je .Lparent
    set_args
    call *ctx_finish(%r12)
.Lparent:
    movl node_level(%r13), %eax
    decl %eax
.Lleave:
    leaq -16(%rbp), %rsp
    popq %r13
    popq %r12
    popq %rbp
    ret
.size nv_othernode, .-nv_othernode

/* Apply one minimal-representative set to a target. */
.globl nv_shortprune
.type nv_shortprune,@function
nv_shortprune:
    xorl %ecx, %ecx
.Lshort_word:
    cmpl %edx, %ecx
    jae .Lshort_done
    movq (%rsi,%rcx,8), %rax
    andq %rax, (%rdi,%rcx,8)
    incl %ecx
    jmp .Lshort_word
.Lshort_done:
    ret
.size nv_shortprune, .-nv_shortprune

/* Entries are two consecutive m-word bitsets. Use a representative set
   when that entry's automorphism fixes every vertex fixed on the path. */
.globl nv_longprune
.type nv_longprune,@function
nv_longprune:
    movl %r8d, %r8d
.Llong_entry:
    cmpq %rcx, %rdx
    jae .Llong_done
    xorl %r9d, %r9d
.Llong_fixed:
    cmpq %r8, %r9
    jae .Llong_apply
    movq (%rdx,%r9,8), %rax
    notq %rax
    testq %rax, (%rsi,%r9,8)
    jnz .Llong_next
    incl %r9d
    jmp .Llong_fixed
.Llong_apply:
    leaq (%rdx,%r8,8), %r10
    xorl %r9d, %r9d
.Llong_word:
    cmpq %r8, %r9
    jae .Llong_next
    movq (%r10,%r9,8), %rax
    andq %rax, (%rdi,%r9,8)
    incl %r9d
    jmp .Llong_word
.Llong_next:
    leaq (%rdx,%r8,8), %rdx
    leaq (%rdx,%r8,8), %rdx
    jmp .Llong_entry
.Llong_done:
    ret
.size nv_longprune, .-nv_longprune

.section .note.GNU-stack,"",@progbits
