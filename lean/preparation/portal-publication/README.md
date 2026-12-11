# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do abelian-bordered long factors force ultimate abelian periodicity?

## Original statement

    Let $\Sigma$ be a finite nonempty alphabet and $w\in\Sigma^\omega$ a right-infinite word. Suppose there is an integer $C\geq 0$ such that every finite contiguous factor $v$ of $w$ with $|v|\geq C$ is abelian bordered. Must $w$ be ultimately abelian periodic?

## Source or original work

    Émilie Charlier, Tero Harju, Svetlana Puzynina, and Luca Q. Zamboni, Abelian bordered factors and periodicity. Section Seven, Question One, PDF page thirteen.

## Definitions and assumptions

    For finite words $x$ and $y$ over $\Sigma$, write $x\sim_{\mathrm{ab}}y$ if $|x|_a=|y|_a$ for every $a\in\Sigma$, where $|x|_a$ counts occurrences of $a$ in $x$.
    
    A finite word $v$ of length $n$ is abelian bordered if there is an integer $m$ with $0<m<n$ such that its prefix and suffix of length $m$ are abelian equivalent. They may overlap.
    
    Ultimate abelian periodicity means there exist a finite prefix $u$ (possibly empty) and nonempty finite blocks $v_0,v_1,\ldots$ such that $w=uv_0v_1\cdots$ and $v_i\sim_{\mathrm{ab}}v_j$ for all $i,j\geq 0$. In particular, the blocks share one positive length.
