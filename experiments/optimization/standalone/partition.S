/* Dense target-cell policy. Match nauty's targetcell arguments. Each
   nonsingleton cell is scored by the number of nontrivially joined cells.
   A pair uses the first vertex of the earlier cell and all vertices of
   the later cell. Return the first maximal score. */
.text
.globl nv_targetcell
.type nv_targetcell,@function
nv_targetcell:
    movl 8(%rsp), %eax
    testl %eax, %eax
    js .Ltarget_scan
    cmpl %ecx, (%rdx,%rax,4)
    jle .Ltarget_scan
    testl %eax, %eax
    jz .Ltarget_return
    cmpl %ecx, -4(%rdx,%rax,4)
    jle .Ltarget_return
.Ltarget_scan:
    movl 24(%rsp), %r10d
    cmpl %r8d, %ecx
    jle .Ltarget_best
    xorl %eax, %eax
.Ltarget_first:
    cmpl %r10d, %eax
    jae .Ltarget_default
    cmpl %ecx, (%rdx,%rax,4)
    jg .Ltarget_return
    incl %eax
    jmp .Ltarget_first
.Ltarget_default:
    xorl %eax, %eax
.Ltarget_return:
    ret

.Ltarget_best:
    pushq %rbp
    movq %rsp, %rbp
    pushq %rbx
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    .set nv_target_graph, -48
    .set nv_target_score, -56
    .set nv_target_right, -60
    .set nv_target_end, -64
    subq $24, %rsp
    movq %rdi, nv_target_graph(%rbp)
    movq %rsi, %rbx
    movq %rdx, %r12
    movl %ecx, %r13d
    movl 24(%rbp), %r14d
    movl 32(%rbp), %r15d
    leaq (,%r15,8), %rax
    subq %rax, %rsp
    leaq (%rsp,%r15,4), %rax
    movq %rax, nv_target_score(%rbp)
    xorl %eax, %eax
    xorl %r11d, %r11d
.Ltarget_starts:
    cmpl %r15d, %eax
    jae .Ltarget_pairs
    cmpl %r13d, (%r12,%rax,4)
    jle .Ltarget_start_next
    movl %eax, (%rsp,%r11,4)
    movq nv_target_score(%rbp), %rdi
    movl $0, (%rdi,%r11,4)
    incl %r11d
.Ltarget_end:
    incl %eax
    cmpl %r13d, (%r12,%rax,4)
    jg .Ltarget_end
.Ltarget_start_next:
    incl %eax
    jmp .Ltarget_starts
.Ltarget_pairs:
    movl %r15d, %eax
    testl %r11d, %r11d
    jz .Ltarget_finish
    movl $1, nv_target_right(%rbp)
.Ltarget_pair_right:
    movl nv_target_right(%rbp), %eax
    cmpl %r11d, %eax
    jae .Ltarget_max
    movl (%rsp,%rax,4), %eax
    movl %eax, %r9d
.Ltarget_right_end:
    cmpl %r13d, (%r12,%r9,4)
    jle .Ltarget_pair_left_init
    incl %r9d
    jmp .Ltarget_right_end
.Ltarget_pair_left_init:
    movl %r9d, nv_target_end(%rbp)
    xorl %r8d, %r8d
.Ltarget_pair_left:
    movl (%rsp,%r8,4), %eax
    movl (%rbx,%rax,4), %eax
    imulq %r14, %rax
    movq nv_target_graph(%rbp), %rdi
    leaq (%rdi,%rax,8), %rdi
    movl nv_target_right(%rbp), %eax
    movl (%rsp,%rax,4), %r9d
    xorl %r10d, %r10d
.Ltarget_adjacency:
    movl (%rbx,%r9,4), %ecx
    movl %ecx, %edx
    shrl $6, %edx
    movq (%rdi,%rdx,8), %rax
    xorl $63, %ecx
    btcq %rcx, %rax
    jnc .Ltarget_missing
    orl $1, %r10d
    jmp .Ltarget_seen
.Ltarget_missing:
    orl $2, %r10d
.Ltarget_seen:
    cmpl $3, %r10d
    je .Ltarget_join
    incl %r9d
    cmpl nv_target_end(%rbp), %r9d
    jbe .Ltarget_adjacency
    jmp .Ltarget_pair_next
.Ltarget_join:
    movq nv_target_score(%rbp), %rax
    incl (%rax,%r8,4)
    movl nv_target_right(%rbp), %edx
    incl (%rax,%rdx,4)
.Ltarget_pair_next:
    incl %r8d
    cmpl nv_target_right(%rbp), %r8d
    jb .Ltarget_pair_left
    incl nv_target_right(%rbp)
    jmp .Ltarget_pair_right
.Ltarget_max:
    movq nv_target_score(%rbp), %rdi
    xorl %eax, %eax
    movl (%rdi), %edx
    movl $1, %ecx
.Ltarget_max_next:
    cmpl %r11d, %ecx
    jae .Ltarget_max_done
    cmpl %edx, (%rdi,%rcx,4)
    jbe .Ltarget_max_advance
    movl %ecx, %eax
    movl (%rdi,%rcx,4), %edx
.Ltarget_max_advance:
    incl %ecx
    jmp .Ltarget_max_next
.Ltarget_max_done:
    movl (%rsp,%rax,4), %eax
.Ltarget_finish:
    leaq -40(%rbp), %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbx
    popq %rbp
    ret
.size nv_targetcell, .-nv_targetcell

/* Individualize tv in the cell at tc. Arguments match nauty's breakout.
   Preserve the old order of the other vertices and activate only tc. */
.globl nv_breakout
.type nv_breakout,@function
nv_breakout:
    movl %edx, %r11d
    movq %rdi, %r10
    movl %ecx, %edx
    movl %ecx, %edi
    movl 8(%rsp), %ecx
    xorl %eax, %eax
.Lbreakout_clear:
    movq %rax, -8(%r9,%rcx,8)
    decl %ecx
    jnz .Lbreakout_clear
    movl %edx, %ecx
    shrl $6, %edx
    xorl $63, %ecx
    movq $1, %rax
    shlq %cl, %rax
    movq %rax, (%r9,%rdx,8)
    movl %edi, %ecx
    movl %r11d, (%rsi,%rcx,4)
    movl %r8d, %eax
.Lbreakout_rotate:
    movl (%r10,%rcx,4), %edx
    movl %eax, (%r10,%rcx,4)
    movl %edx, %eax
    incl %ecx
    cmpl %r8d, %edx
    jne .Lbreakout_rotate
    ret
.size nv_breakout, .-nv_breakout

/* Cheap automorphism predicate on a valid partition. Arguments match
   nauty's cheapautom, including the early rejection for directed graphs. */
.globl nv_cheapautom
.type nv_cheapautom,@function
nv_cheapautom:
    xorl %eax, %eax
    testl %edx, %edx
    jnz .Lcheap_done
    xorl %r8d, %r8d
    movl %ecx, %r9d
.Lcheap_cell:
    cmpl %ecx, %eax
    jae .Lcheap_check
    decl %r9d
    cmpl %esi, (%rdi,%rax,4)
    jle .Lcheap_next
    incl %r8d
.Lcheap_end:
    incl %eax
    cmpl %esi, (%rdi,%rax,4)
    jg .Lcheap_end
.Lcheap_next:
    incl %eax
    jmp .Lcheap_cell
.Lcheap_check:
    xorl %eax, %eax
    cmpl $4, %r9d
    jle .Lcheap_yes
    incl %r8d
    cmpl %r8d, %r9d
    jg .Lcheap_done
.Lcheap_yes:
    movl $1, %eax
.Lcheap_done:
    ret
.size nv_cheapautom, .-nv_cheapautom

/* Reopen the cells below the receiving level on backtrack.
   Arguments: ptn, level, n, infinity marker. */
.globl nv_recover_ptn
.type nv_recover_ptn,@function
nv_recover_ptn:
    xorl %eax, %eax
.Lrecover_next:
    cmpl %edx, %eax
    jae .Lrecover_done
    cmpl %esi, (%rdi,%rax,4)
    jle .Lrecover_advance
    movl %ecx, (%rdi,%rax,4)
.Lrecover_advance:
    incl %eax
    jmp .Lrecover_next
.Lrecover_done:
    ret
.size nv_recover_ptn, .-nv_recover_ptn
.section .note.GNU-stack,"",@progbits
