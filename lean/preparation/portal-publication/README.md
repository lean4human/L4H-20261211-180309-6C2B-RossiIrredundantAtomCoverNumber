# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum covers by irredundant atom generators of permutohedron faces

## Original statement

    For each face $x$ of the type A permutohedron, determine the least number of inclusion-minimal sets of atoms generating $x$ whose union is $\operatorname{At}(x)$. The covering sets may overlap. The empty family covers the empty set.
    
    For each $T\subseteq\operatorname{At}(x)$, compute $g_x(T)$ by counting the subsets $A\subseteq T$ that pass two tests. The join of $A$ is $x$, and deleting any single atom from $A$ changes that join. These tests use the intersection of the permutation cut sets for a nonempty $A$ and the bottom element for an empty $A$. Put $s=|\operatorname{At}(x)|$. For $k\ge 0$, set
    $$
    W_x(k)=\sum_{T\subseteq\operatorname{At}(x)}(-1)^{s-|T|}g_x(T)^k .
    $$
    Establish that the requested least number is
    $$
    \sum_{k=0}^{s-1}\mathbf{1}_{\{W_x(k)=0\}} .
    $$
    The sum is empty when $s=0$, and a zeroth power is one.

## Source or original work

    Giovanni Rossi posed the covering question in the first version of Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron. Page twenty-six, Section Ten dot Three, item four, second question.

## Definitions and assumptions

    Let $n\ge 3$ and $x\in L_n$. The elements of $L_n$ are the ordered set partitions of $[n]=\{1,\ldots,n\}$ ordered by merging adjacent blocks, together with an added bottom element $\bot$. Write $C(x)$ for the chain of nonempty proper cumulative unions of blocks of a face other than $\bot$. An atom is a permutation, viewed as a partition into singleton blocks, and its cut set consists of its nonempty proper prefixes as sets. Write $\operatorname{At}(x)$ for the atoms below $x$. A permutation is below a face other than $\bot$ exactly when its cut set contains $C(x)$. No atom lies below $\bot$. For a nonempty set of atoms, the cut set of its join is the intersection of their cut sets. A set of atoms is an irredundant generating set for $x$ if it joins to $x$ and every proper subset has join strictly below $x$.
