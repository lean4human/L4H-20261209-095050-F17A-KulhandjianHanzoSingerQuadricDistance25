# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kulhandjian–Hanzo Conjecture 25 on the distance of odd-prime Singer–quadric qudit codes

## Original statement

    For every odd prime $p$ and every primitive $\alpha\in\mathbb F_{p^3}^{\times}$, does the Singer–quadric stabilizer code $\mathcal Q(p,2)$ constructed using $\alpha$ satisfy
    $$
    d_{\min}(\mathcal Q(p,2))\le p+1?
    $$
    Equivalently, with $S$ the stabilizer row space, there exists a Pauli vector $v\in S^{\perp_{\mathrm{sym}}}\setminus S$ of Pauli weight at most $p+1$.

## Source or original work

    Michel Kulhandjian and Lajos Hanzo, Singer-Difference-Set Qudit Stabilizer Codes from Non-Degenerate Quadrics in PG(d, q): Construction, Structural Theorems, and Monte-Carlo Performance, arXiv:2610.02392v1 (1 October 2026). Section VII, PDF p. 19, Conjecture 25 (“Flagship distance, original”).

## Definitions and assumptions

    Let $n=p^2+p+1$ and let $\operatorname{Tr}$ denote the trace from $\mathbb F_{p^3}$ to $\mathbb F_p$. For $0\le i<n$, let $\tau_H(i)$ and $\tau_Q(i)$ be the respective indicators of $\operatorname{Tr}(\alpha^i)=0$ and $\operatorname{Tr}(\alpha^{2i})=0$.
    
    Over $\mathbb F_p$, form $A=\operatorname{circ}(\tau_H)$, $M_Q=\operatorname{circ}(\tau_Q)$ and $H=(A\mid M_QA)$, with $\operatorname{circ}(u)_{ij}=u_{(i-j)\bmod n}$. The space $S=\operatorname{rowspan}_{\mathbb F_p}(H)$ has symplectic orthogonal $S^{\perp_{\mathrm{sym}}}$ for the pairing $\langle(z,x),(z',x')\rangle_{\mathrm{sym}}=z\cdot x'-x\cdot z'$. The Pauli weight of $(z,x)$ counts the positions $i$ with $z_i\ne 0$ or $x_i\ne 0$. The minimum distance is the least such weight on $S^{\perp_{\mathrm{sym}}}\setminus S$.
