# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can the W-state bond dimension grow sublinearly?

## Original statement

    For each positive integer $n$, let $d(n)$ be the least positive bond dimension of a translation-invariant matrix product state representation with periodic boundary conditions of the normalized $n$-qubit W-state. Theorem One gives $d(n)\le \lfloor n/2\rfloor+1$.
    
    Can this linear upper bound be replaced by a sublinear upper bound as $n\to\infty$? Equivalently, does $d(n)=o(n)$ hold? This asks whether
    $$
    \forall \varepsilon\in\mathbb{R}_{>0}\ \exists N\in\mathbb{Z}_{\ge 1}\ \forall n\in\mathbb{Z}_{\ge 1},\qquad n\ge N \implies d(n)\le \varepsilon n.
    $$

## Source or original work

    Petr Klimov, Richik Sengupta and Jacob Biamonte. On Translation-Invariant Matrix Product States and advances in MPS representations of the W-state. arXiv version two, 2023. Section Four, Problem Five, page seventeen. The discussion of asymptotic order and the leading constant follows Definition Five on page five and Theorem One on page nine.

## Definitions and assumptions

    In bond dimension $d$, the representation uses the same pair of complex $d\times d$ matrices $A_0,A_1$ at every site. For every binary word $w=(w_1,\ldots,w_n)\in\{0,1\}^n$, the ordered product must satisfy
    $$
    \operatorname{Tr}(A_{w_1}\cdots A_{w_n}) =
    \begin{cases}
    \frac{1}{\sqrt{n}}, & \sum_{j=1}^n w_j=1,\\
    0, & \sum_{j=1}^n w_j\ne 1.
    \end{cases}
    $$
