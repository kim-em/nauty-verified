#ifndef NV_POLICY_H
#define NV_POLICY_H

#define P_FIRSTLAB 0
#define P_CANONLAB 8
#define P_FIRSTCODE 16
#define P_CANONCODE 24
#define P_FIRSTTC 32
#define P_PERM 40
#define P_SEEN 48
#define P_CANONG 56
#define P_WORKSPACE 64
#define P_WORKEND 72
#define P_WORKNEXT 80
#define P_EMIT 88
#define P_EQFIRST 96
#define P_EQCANON 100
#define P_GCAFIRST 104
#define P_GCACANON 108
#define P_CANONLEVEL 112
#define P_NONCHEAP 116
#define P_ALLSAME 120
#define P_COMP 124
#define P_NEEDSHORT 128
#define P_COSET 132
#define P_ORBITS 136
#define P_GENERATORS 140
#define P_MAXLEVEL 144
#define P_CANUPDATES 184
#define P_BADLEAVES 152
#define P_STABVERTEX 160

#ifndef __ASSEMBLER__
#include "search.h"

struct nv_policy {
    int *firstlab, *canonlab, *firstcode, *canoncode, *firsttc;
    int *perm, *seen;
    uint64_t *canong, *workspace, *workend, *worknext;
    void (*emit)(int, int *, int *, int, int, int);
    int eqfirst, eqcanon, gcafirst, gcacanon, canonlevel, noncheap, allsame;
    int comp, needshort, coset, orbits, generators, maxlevel;
    uint64_t badleaves;
    int stabvertex;
    double grpsize1;
    int grpsize2;
    uint64_t canupdates;
};

int nv_policy_before_target(struct nv_search *, const struct nv_node *);
int nv_policy_process(struct nv_search *, const struct nv_node *);
void nv_policy_after_child(struct nv_search *, const struct nv_node *, int);
void nv_policy_before_child(struct nv_search *, const struct nv_node *);
void nv_policy_finish(struct nv_search *, const struct nv_node *);
#endif
#endif
