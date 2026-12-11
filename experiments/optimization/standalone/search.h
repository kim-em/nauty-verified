#ifndef NV_SEARCH_H
#define NV_SEARCH_H

#include <stdint.h>

struct nv_node {
    uint64_t *target;
    int level;
    int cells;
    int first;
    int code;
    int target_start;
    int target_size;
    int vertex;
    int first_vertex;
    int index;
    int children;
};

struct nv_search {
    const uint64_t *graph;
    int *lab;
    int *ptn;
    uint64_t *active;
    int *count;
    uint64_t *fixed;
    int *orbits;
    void *policy;
    int n;
    int m;
    int tc_level;
    int digraph;
    uint64_t nodes;
    uint64_t targets;
    /* Called after refinement. Return -2 to omit target construction,
       -1 to use the default target choice, or a target position hint. */
    int (*before_target)(struct nv_search *, const struct nv_node *);
    /* Called after target construction. May delete vertices from target.
       Return a lower level to backjump or the current level to continue. */
    int (*process)(struct nv_search *, const struct nv_node *);
    /* After clearing the child's fixed point, before recovery. Callback
       may update policy state and delete vertices from target. */
    void (*after_child)(struct nv_search *, const struct nv_node *, int);
    /* Called after a complete sweep or when a node has no target.
       A lower return level from process or a child bypasses this hook. */
    void (*finish)(struct nv_search *, const struct nv_node *);
    /* After individualization and fixed-point insertion, before descent. */
    void (*before_child)(struct nv_search *, const struct nv_node *);
};

/* The caller supplies a valid level partition, active bitset of cell starts,
   and fixed points from ancestors. 'm' is strictly positive. Orbits may be
   null for exhaustive traversal. The hooks may be null. Mutable buffers
   have the sizes of their analogues in dense nauty. Levels start at 1. */
int nv_firstpathnode(struct nv_search *search, int level, int cells);
int nv_othernode(struct nv_search *search, int level, int cells);

void nv_shortprune(uint64_t *target, const uint64_t *representatives, int m);
void nv_longprune(uint64_t *target, const uint64_t *fixed,
                  const uint64_t *bottom, const uint64_t *top, int m);

#endif
