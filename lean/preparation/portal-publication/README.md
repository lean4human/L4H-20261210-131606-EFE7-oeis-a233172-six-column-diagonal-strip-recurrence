# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The OEIS A233172 recurrence conjecture for six-column arrays

## Original statement

    For each integer $n\ge 1$, let $a(n)$ count the $n\times 6$ arrays satisfying the rules below. Prove that for every integer $n\ge 11$,
    
    $$
    \begin{aligned}
    a(n)={}&1216a(n-1)-303104a(n-2)-6553600a(n-3)\\
           &+6056574976a(n-4)-287762808832a(n-5)-18622978195456a(n-6)\\
           &+1482141674242048a(n-7)-15199648742375424a(n-8)\\
           &-522417556774977536a(n-9)+5764607523034234880a(n-10).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A233172 (entry dated 5 December 2013, bibkey hardin2013a233172). The array rules are in the entry name, the starting index in OFFSET (1,1), and the empirical recurrence in FORMULA.

## Definitions and assumptions

    The entries belong to $\{0,1,2,3,4,5\}$, and the top-left entry is $0$. Any two horizontally adjacent cells, or diagonally adjacent cells in either direction, must have distinct entries whose sum is different from $5$. Vertical adjacency imposes no restriction.
    
    Read the rows from top to bottom and each row from left to right. Each occurrence of $2$, $3$, or $4$ must have an earlier $1$, and each occurrence of $3$ must also have an earlier $2$. There is no additional requirement that every value occur. The recurrence is an equality in $\mathbb{Z}$.
