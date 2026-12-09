# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fokkink–Rust’s question on the B-row of 2-Splythoff Nim and the Tribonacci word

## Original statement

    Let $\omega$ be the Tribonacci word obtained by iterating the substitution $\theta(0)=01$, $\theta(1)=02$, $\theta(2)=0$ on $0$. Number its letter positions starting at $1$. For each integer $n\ge 1$, let $X_n$ and $Z_n$ be the positions of the $n$th $0$ and the $n$th $2$, respectively.
    
    List the nonzero P-positions of 2-Splythoff Nim as $(A_n,B_n)$, with $A_n\le B_n$, in increasing order of $A_n$, starting at $n=1$. Is the following identity true for every integer $n\ge 1$?
    
    $$
    B_n=Z_n-X_n.
    $$

## Source or original work

    Robbert Fokkink and Dan Rust, A Modification of Wythoff Nim, arXiv:1904.08339v2 (2019). §10, printed p. 18, paragraph immediately before Table 9.

## Definitions and assumptions

    The game has two piles of nonnegative sizes and uses normal play. A move can remove a positive number of counters from one pile, or remove positive numbers $r$ and $s$ from the two piles with $|r-s|<2$. If such a double move empties one pile and leaves counters in the other, the player may split the remaining counters into two nonempty piles as part of the same move.
    
    A P-position is a losing position for the player to move. The row in the question lists the larger pile sizes $B_n$. The terminal P-position $(0,0)$ is omitted from this row.
