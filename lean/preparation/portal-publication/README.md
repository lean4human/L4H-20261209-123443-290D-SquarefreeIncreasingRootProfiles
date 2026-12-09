# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bouvel–Fertin–Vialette’s increasing-root profile question for squarefree lengths

## Original statement

    For a positive squarefree integer $n$, let $P(n)=\{k : k\mid n,\ 1<k<n\}$, ordered by divisibility. A permutation $\pi$ of $\{1,\ldots,n\}$ admits an increasing $k$-root if its positions can be partitioned into $k$ subsequences of length $n/k$ whose values are strictly increasing in position order. Its increasing-root profile $E^*(\pi)$ is the set of $k\in P(n)$ for which it admits an increasing $k$-root.
    
    Is the following classification valid? Every upward-closed subset $U$ of $P(n)$ is exactly $E^*(\pi)$ for some permutation $\pi$ if and only if either $n$ has at most two distinct prime factors, or $n=pqr$ for primes $p<q<r$ and there are no nonnegative integers $a,b$ with $r=ap+bq$.

## Source or original work

    Mathilde Bouvel, Guillaume Fertin, and Stéphane Vialette, Equitable Increasing Decompositions of Permutations, arXiv:2612.05879v1 (3 December 2026). §5.2, p. 33, first question in the paragraph beginning “Generally, several questions may be asked on the root profiles that can appear.” §5.1, p. 31, defines the divisor poset and the exact root profile. §1.2, p. 2, defines an increasing k-root.

## Definitions and assumptions

    The integer $n$ is positive and squarefree. Length one is included. Upward closure is relative to the nontrivial proper divisors, and the witnessing permutation may depend on the chosen subset. The coefficients $a,b$ may be zero.
