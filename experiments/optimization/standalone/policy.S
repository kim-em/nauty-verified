/* Dense canonical search policy for the harness configuration. */
#include "policy.h"
.text
.set graph, 0
.set lab, 8
.set ptn, 16
.set fixed, 40
.set orbits, 48
.set policy, 56
.set n, 64
.set m, 68
.set digraph, 76

.set target, 0
.set level, 8
.set cells, 12
.set first, 16
.set code, 20
.set tc, 24
.set size, 28
.set vertex, 32
.set firstvertex, 36
.set index, 40

.macro function name
.globl \name
.type \name,@function
\name:
.endm
.macro end name
.size \name, .-\name
.endm

/* Callbacks with a frame keep the context, node and policy in these
   registers. Their internal helpers use the same convention. */
.macro enter
    pushq %r12
    pushq %r13
    pushq %r14
    movq %rdi, %r12
    movq %rsi, %r13
    movq policy(%rdi), %r14
.endm
.macro leave
    popq %r14
    popq %r13
    popq %r12
    ret
.endm

function nv_policy_before_target
    movq policy(%rdi), %r8
    movl level(%rsi), %ecx
    movl code(%rsi), %edx
    movq P_FIRSTCODE(%r8), %r9
    cmpl $0, first(%rsi)
    je .Lbefore_other
    movl %edx, (%r9,%rcx,4)
    movl $-1, %eax
    ret
.Lbefore_other:
    leal -1(%rcx), %eax
    cmpl %eax, P_EQFIRST(%r8)
    jne .Lcompare_canon_code
    cmpl (%r9,%rcx,4), %edx
    jne .Lcompare_canon_code
    movl %ecx, P_EQFIRST(%r8)
.Lcompare_canon_code:
    movq P_CANONCODE(%r8), %r9
    cmpl %eax, P_EQCANON(%r8)
    jne .Lsave_improved_code
    cmpl (%r9,%rcx,4), %edx
    jl .Lsmaller_code
    jg .Lgreater_code
    movl %ecx, P_EQCANON(%r8)
    movl $0, P_COMP(%r8)
    jmp .Lsave_improved_code
.Lsmaller_code:
    movl $-1, P_COMP(%r8)
    jmp .Lsave_improved_code
.Lgreater_code:
    movl $1, P_COMP(%r8)
.Lsave_improved_code:
    cmpl $0, P_COMP(%r8)
    jle .Lselect_hint
    movl %edx, (%r9,%rcx,4)
.Lselect_hint:
    movl $-1, %eax
    cmpl $0, P_COMP(%r8)
    jge .Lbefore_return
    movl $-2, %eax
    cmpl %ecx, P_EQFIRST(%r8)
    jne .Lbefore_return
    movq P_FIRSTTC(%r8), %r9
    movl (%r9,%rcx,4), %eax
.Lbefore_return:
    ret
end nv_policy_before_target

function nv_policy_before_child
    cmpl $0, first(%rsi)
    je .Lbefore_child_return
    movq policy(%rdi), %rax
    movl vertex(%rsi), %edx
    movl %edx, P_COSET(%rax)
.Lbefore_child_return:
    ret
end nv_policy_before_child

function nv_policy_after_child
    /* First-child globals are set even when the return skips recovery. */
    enter
    movl level(%r13), %eax
    movl vertex(%r13), %ecx
    cmpl firstvertex(%r13), %ecx
    jne .Lchild_check_return
    cmpl $0, first(%r13)
    je .Lchild_check_return
    movl %eax, P_GCAFIRST(%r14)
    movl %ecx, P_STABVERTEX(%r14)
.Lchild_check_return:
    cmpl %eax, %edx
    jl .Lchild_return
    call .Lshortprune
    cmpl $0, first(%r13)
    jne .Lrecover
    movl vertex(%r13), %eax
    cmpl firstvertex(%r13), %eax
    jne .Lrecover
    movq target(%r13), %rdi
    movq fixed(%r12), %rsi
    movq P_WORKSPACE(%r14), %rdx
    movq P_WORKNEXT(%r14), %rcx
    movl m(%r12), %r8d
    call nv_longprune
.Lrecover:
    movl level(%r13), %eax
    cmpl %eax, P_NONCHEAP(%r14)
    jle .Lrecover_first
    leal 1(%rax), %edx
    movl %edx, P_NONCHEAP(%r14)
.Lrecover_first:
    cmpl %eax, P_EQFIRST(%r14)
    jle .Lrecover_gca
    movl %eax, P_EQFIRST(%r14)
.Lrecover_gca:
    cmpl %eax, P_GCACANON(%r14)
    jle .Lrecover_canon
    movl %eax, P_GCACANON(%r14)
.Lrecover_canon:
    cmpl %eax, P_EQCANON(%r14)
    jl .Lchild_return
    movl %eax, P_EQCANON(%r14)
    movl $0, P_COMP(%r14)
.Lchild_return:
    leave
end nv_policy_after_child

function nv_policy_finish
    cmpl $0, first(%rsi)
    je .Lfinish_return
    movl size(%rsi), %eax
    testl %eax, %eax
    jz .Lfinish_return
    cmpl index(%rsi), %eax
    jne .Lfinish_return
    movq policy(%rdi), %rax
    movl level(%rsi), %ecx
    incl %ecx
    cmpl %ecx, P_ALLSAME(%rax)
    jne .Lfinish_return
    decl P_ALLSAME(%rax)
.Lfinish_return:
    ret
end nv_policy_finish

function nv_policy_process
    enter
    movl level(%r13), %eax
    cmpl $0, first(%r13)
    je .Lprocess_other
    movq P_FIRSTTC(%r14), %rdx
    movl tc(%r13), %ecx
    movl %ecx, (%rdx,%rax,4)
    movl cells(%r13), %ecx
    cmpl n(%r12), %ecx
    je .Lfirst_terminal
    cmpl %eax, P_NONCHEAP(%r14)
    jl .Lcontinue
    call .Lset_noncheap
    jmp .Lcontinue

.Lfirst_terminal:
    movl %eax, P_MAXLEVEL(%r14)
    movl %eax, P_GCAFIRST(%r14)
    movl %eax, P_ALLSAME(%r14)
    movl %eax, P_EQFIRST(%r14)
    movq P_FIRSTCODE(%r14), %rdx
    movl $32767, 4(%rdx,%rax,4)
    movq P_FIRSTTC(%r14), %rdx
    movl $-1, 4(%rdx,%rax,4)
    movq lab(%r12), %rsi
    movq P_FIRSTLAB(%r14), %rdi
    movl n(%r12), %ecx
    rep movsl
    movq P_FIRSTCODE(%r14), %rsi
    movq P_CANONCODE(%r14), %rdi
    leal 2(%rax), %ecx
    rep movsl
    call .Lreplace_canon
    movl level(%r13), %eax
    decl %eax
    jmp .Lprocess_return

.Lprocess_other:
    cmpl $0, P_COMP(%r14)
    jge .Lclassify
    cmpl $-1, tc(%r13)
    je .Lclassify
    movq P_FIRSTTC(%r14), %rdx
    movl (%rdx,%rax,4), %ecx
    cmpl tc(%r13), %ecx
    je .Lclassify
    leal -1(%rax), %ecx
    movl %ecx, P_EQFIRST(%r14)
.Lclassify:
    cmpl %eax, P_EQFIRST(%r14)
    je .Lcell_check
    cmpl $0, P_COMP(%r14)
    jl .Lbad_leaf
.Lcell_check:
    movl cells(%r13), %ecx
    cmpl n(%r12), %ecx
    jne .Linternal
    cmpl %eax, P_EQFIRST(%r14)
    jne .Lcompare_canon
    movq P_FIRSTLAB(%r14), %rdi
    call .Lmake_perm
    movl P_GCAFIRST(%r14), %eax
    cmpl P_NONCHEAP(%r14), %eax
    jge .Lfirst_automorphism
    movq graph(%r12), %rdi
    movq P_PERM(%r14), %rsi
    movl digraph(%r12), %edx
    movl m(%r12), %ecx
    movl n(%r12), %r8d
    call isautom
    testl %eax, %eax
    jnz .Lfirst_automorphism
.Lcompare_canon:
    movl P_COMP(%r14), %eax
    testl %eax, %eax
    jnz .Lcanon_decision
    movl level(%r13), %eax
    cmpl P_CANONLEVEL(%r14), %eax
    movl $1, %eax
    jl .Lsave_canon_decision
    xorl %edi, %edi
    call .Lcanon_graph
.Lsave_canon_decision:
    movl %eax, P_COMP(%r14)
.Lcanon_decision:
    testl %eax, %eax
    jl .Lbad_leaf
    jg .Lbetter_leaf
    call .Lmaxlevel
    movq P_CANONLAB(%r14), %rdi
    call .Lmake_perm
    call .Lremember_perm
    call .Ljoin_orbits
    cmpl P_ORBITS(%r14), %eax
    je .Lcanon_backjump
    movl %eax, P_ORBITS(%r14)
    call .Lemit
    movslq P_COSET(%r14), %rax
    movq orbits(%r12), %rdx
    cmpl %eax, (%rdx,%rax,4)
    jl .Lfirst_backjump
.Lcanon_backjump:
    movl P_GCACANON(%r14), %eax
    cmpl P_GCAFIRST(%r14), %eax
    je .Lprocess_return
    movl $1, P_NEEDSHORT(%r14)
    jmp .Lprocess_return
.Lfirst_automorphism:
    call .Lmaxlevel
    call .Lremember_perm
    call .Ljoin_orbits
    movl %eax, P_ORBITS(%r14)
    call .Lemit
.Lfirst_backjump:
    movl P_GCAFIRST(%r14), %eax
    jmp .Lprocess_return
.Lbetter_leaf:
    call .Lmaxlevel
    call .Lreplace_canon
    jmp .Lterminal_pruning
.Lbad_leaf:
    call .Lmaxlevel
    incq P_BADLEAVES(%r14)
.Lterminal_pruning:
    movl level(%r13), %eax
    cmpl P_NONCHEAP(%r14), %eax
    je .Lterminal_level
    call .Lremember_ptn
.Lterminal_level:
    movl P_ALLSAME(%r14), %eax
    movl P_EQCANON(%r14), %edx
    decl %eax
    cmpl %edx, %eax
    cmovl %edx, %eax
    movl P_NONCHEAP(%r14), %edx
    decl %edx
    cmpl %edx, %eax
    cmovg %edx, %eax
    movl level(%r13), %edx
    cmpl %edx, P_NONCHEAP(%r14)
    je .Lprocess_return
    cmpl %eax, P_GCAFIRST(%r14)
    je .Lprocess_return
    movl $1, P_NEEDSHORT(%r14)
    jmp .Lprocess_return
.Linternal:
    call .Lshortprune
    call .Lset_noncheap
.Lcontinue:
    movl level(%r13), %eax
.Lprocess_return:
    leave
end nv_policy_process

.Lmaxlevel:
    movl level(%r13), %eax
    cmpl %eax, P_MAXLEVEL(%r14)
    jge .Lmax_return
    movl %eax, P_MAXLEVEL(%r14)
.Lmax_return:
    ret

.Lset_noncheap:
    movl level(%r13), %ecx
    cmpl $0, digraph(%r12)
    jne .Lnoncheap
    movl n(%r12), %eax
    subl cells(%r13), %eax
    cmpl $4, %eax
    jle .Lcheap
    movq ptn(%r12), %r8
    xorl %edx, %edx
    movl $1, %r9d
.Lcheap_cell:
    cmpl n(%r12), %edx
    jge .Lcheap_count
    cmpl %ecx, (%r8,%rdx,4)
    jle .Lcheap_advance
    incl %r9d
.Lcheap_skip:
    incl %edx
    cmpl %ecx, (%r8,%rdx,4)
    jg .Lcheap_skip
.Lcheap_advance:
    incl %edx
    jmp .Lcheap_cell
.Lcheap_count:
    cmpl %r9d, %eax
    jle .Lcheap
.Lnoncheap:
    incl %ecx
    movl %ecx, P_NONCHEAP(%r14)
.Lcheap:
    ret

.Lshortprune:
    cmpl $0, P_NEEDSHORT(%r14)
    je .Lshort_return
    movl $0, P_NEEDSHORT(%r14)
    movl m(%r12), %edx
    movq P_WORKNEXT(%r14), %rsi
    leaq (,%rdx,8), %rax
    subq %rax, %rsi
    movq target(%r13), %rdi
    jmp nv_shortprune
.Lshort_return:
    ret

/* Set work permutation from the given reference labelling to this node. */
.Lmake_perm:
    movq lab(%r12), %rsi
    movq P_PERM(%r14), %rdx
    xorl %ecx, %ecx
.Lmap_next:
    cmpl n(%r12), %ecx
    jge .Lmap_done
    movl (%rdi,%rcx,4), %eax
    movl (%rsi,%rcx,4), %r8d
    movl %r8d, (%rdx,%rax,4)
    incl %ecx
    jmp .Lmap_next
.Lmap_done:
    ret

.Lemit:
    incl P_GENERATORS(%r14)
    movq P_EMIT(%r14), %rax
    testq %rax, %rax
    jz .Lemit_done
    movl P_GENERATORS(%r14), %edi
    movq P_PERM(%r14), %rsi
    movq orbits(%r12), %rdx
    movl P_ORBITS(%r14), %ecx
    movl P_STABVERTEX(%r14), %r8d
    movl n(%r12), %r9d
    jmp *%rax
.Lemit_done:
    ret

.Lreplace_canon:
    movl level(%r13), %eax
    movl %eax, P_CANONLEVEL(%r14)
    movl %eax, P_EQCANON(%r14)
    movl %eax, P_GCACANON(%r14)
    movl $0, P_COMP(%r14)
    incq P_CANUPDATES(%r14)
    movq P_CANONCODE(%r14), %rdx
    movl $32767, 4(%rdx,%rax,4)
    movq lab(%r12), %rsi
    movq P_CANONLAB(%r14), %rdi
    movl n(%r12), %ecx
    rep movsl
    movl $1, %edi
    jmp .Lcanon_graph

/* Build each relabelled row a word at a time. In compare mode, compare
   unsigned words in row-major order and stop at the first difference. */
.Lcanon_graph:
    pushq %rbx
    pushq %rbp
    pushq %r15
    movl %edi, %ebp
    movq lab(%r12), %r15
    movq P_CANONG(%r14), %rdi
    xorl %r8d, %r8d
.Lgraph_row:
    cmpl n(%r12), %r8d
    jge .Lgraph_equal
    movl (%r15,%r8,4), %esi
    movl m(%r12), %eax
    imulq %rax, %rsi
    shlq $3, %rsi
    addq graph(%r12), %rsi
    xorl %r9d, %r9d
    xorl %r10d, %r10d
.Lgraph_word:
    xorl %ebx, %ebx
    movabsq $0x8000000000000000, %r11
.Lgraph_bit:
    cmpl n(%r12), %r10d
    jge .Lgraph_word_ready
    movl (%r15,%r10,4), %ecx
    movl %ecx, %edx
    shrl $6, %edx
    xorl $63, %ecx
    movq (%rsi,%rdx,8), %rax
    btcq %rcx, %rax
    jnc .Lgraph_next_bit
    orq %r11, %rbx
.Lgraph_next_bit:
    incl %r10d
    shrq $1, %r11
    jnz .Lgraph_bit
.Lgraph_word_ready:
    testl %ebp, %ebp
    jz .Lgraph_compare
    movq %rbx, (%rdi)
    jmp .Lgraph_next_word
.Lgraph_compare:
    cmpq (%rdi), %rbx
    jb .Lgraph_less
    ja .Lgraph_more
.Lgraph_next_word:
    addq $8, %rdi
    incl %r9d
    cmpl m(%r12), %r9d
    jl .Lgraph_word
    incl %r8d
    jmp .Lgraph_row
.Lgraph_equal:
    xorl %eax, %eax
    jmp .Lgraph_done
.Lgraph_less:
    movl $-1, %eax
    jmp .Lgraph_done
.Lgraph_more:
    movl $1, %eax
.Lgraph_done:
    popq %r15
    popq %rbp
    popq %rbx
    ret

/* Union orbit roots by their least vertex. The forward pass flattens
   paths because every nontrivial parent link goes to a smaller index. */
.Ljoin_orbits:
    movq orbits(%r12), %rdi
    movq P_PERM(%r14), %rsi
    xorl %ecx, %ecx
.Ljoin_vertex:
    cmpl n(%r12), %ecx
    jge .Lflatten
    movl (%rsi,%rcx,4), %r8d
    cmpl %r8d, %ecx
    je .Ljoin_next
    movl %ecx, %eax
.Lroot_one:
    movl (%rdi,%rax,4), %edx
    cmpl %edx, %eax
    movl %edx, %eax
    jne .Lroot_one
.Lroot_two:
    movl (%rdi,%r8,4), %edx
    cmpl %edx, %r8d
    movl %edx, %r8d
    jne .Lroot_two
    cmpl %eax, %r8d
    je .Ljoin_next
    jl .Ljoin_swap
    movl %eax, (%rdi,%r8,4)
    jmp .Ljoin_next
.Ljoin_swap:
    movl %r8d, (%rdi,%rax,4)
.Ljoin_next:
    incl %ecx
    jmp .Ljoin_vertex
.Lflatten:
    xorl %eax, %eax
    xorl %ecx, %ecx
.Lflatten_vertex:
    cmpl n(%r12), %ecx
    jge .Ljoin_done
    movl (%rdi,%rcx,4), %edx
    movl (%rdi,%rdx,4), %edx
    movl %edx, (%rdi,%rcx,4)
    cmpl %ecx, %edx
    jne .Lflatten_next
    incl %eax
.Lflatten_next:
    incl %ecx
    jmp .Lflatten_vertex
.Ljoin_done:
    ret

/* Reserve and clear the next pair of fixed-point and representative bitsets.
   Once full, overwrite the last entry, matching the dense workspace policy. */
.Lreserve_entry:
    movq P_WORKNEXT(%r14), %rdi
    movl m(%r12), %ecx
    leaq (,%rcx,8), %rdx
    addl %ecx, %ecx
    leaq (,%rcx,8), %rax
    cmpq P_WORKEND(%r14), %rdi
    jne .Lreserve_position
    subq %rax, %rdi
.Lreserve_position:
    movq %rdi, %r8
    leaq (%rdi,%rdx), %r9
    addq %rdi, %rax
    movq %rax, P_WORKNEXT(%r14)
    xorl %eax, %eax
    rep stosq
    ret

.macro mark base, item
    movl \item, %eax
    movl %eax, %edx
    shrl $6, %edx
    xorl $63, %eax
    andl $63, %eax
    pushq %rcx
    movl %eax, %ecx
    movq $1, %rax
    shlq %cl, %rax
    orq %rax, (\base,%rdx,8)
    popq %rcx
.endm

.Lremember_perm:
    call .Lreserve_entry
    movq P_SEEN(%r14), %rdi
    movl n(%r12), %ecx
    rep stosl
    movq P_SEEN(%r14), %rdi
    movq P_PERM(%r14), %rsi
    xorl %ecx, %ecx
.Lperm_vertex:
    cmpl n(%r12), %ecx
    jge .Lremember_done
    cmpl %ecx, (%rsi,%rcx,4)
    jne .Lperm_cycle_check
    mark %r8, %ecx
    jmp .Lperm_mark
.Lperm_cycle_check:
    cmpl $0, (%rdi,%rcx,4)
    jne .Lperm_next
    movl %ecx, %r10d
.Lperm_cycle:
    movl $1, (%rdi,%r10,4)
    movl (%rsi,%r10,4), %r10d
    cmpl %ecx, %r10d
    jne .Lperm_cycle
.Lperm_mark:
    mark %r9, %ecx
.Lperm_next:
    incl %ecx
    jmp .Lperm_vertex

.Lremember_ptn:
    call .Lreserve_entry
    movq lab(%r12), %rdi
    movq ptn(%r12), %rsi
    movl P_NONCHEAP(%r14), %r11d
    xorl %ecx, %ecx
.Lptn_cell:
    cmpl n(%r12), %ecx
    jge .Lremember_done
    movl (%rdi,%rcx,4), %r10d
    cmpl %r11d, (%rsi,%rcx,4)
    jg .Lptn_min
    mark %r8, %r10d
    jmp .Lptn_mark
.Lptn_min:
    incl %ecx
    movl (%rdi,%rcx,4), %eax
    cmpl %eax, %r10d
    cmovg %eax, %r10d
    cmpl %r11d, (%rsi,%rcx,4)
    jg .Lptn_min
.Lptn_mark:
    mark %r9, %r10d
    incl %ecx
    jmp .Lptn_cell
.Lremember_done:
    ret

.section .note.GNU-stack,"",@progbits
