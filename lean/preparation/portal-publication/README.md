# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Same-phase excess pseudo-entropy non-positivity in the periodic Su–Schrieffer–Heeger model

## Original statement

    Consider a periodic Su–Schrieffer–Heeger (SSH) chain of $N$ unit cells. In the spinless fermionic Fock space, write $a_m$ and $b_m$ for the annihilation operators of the two modes in cell $m$. With intercell hopping $w=1$ and $a_{N+1}=a_1$, the Hamiltonian at intracell hopping $v\in\mathbb R$ is
    $$
    H(v)=v\sum_{m=1}^N(b_m^\dagger a_m+a_m^\dagger b_m)
         +\sum_{m=1}^N(a_{m+1}^\dagger b_m+b_m^\dagger a_{m+1}).
    $$
    
    Let $A$ be the first $L$ complete cells, where $1\le L<N$, and let $B$ contain the remaining modes. For each $i=1,2$, let $\psi_i$ be a nonzero ground-state vector of $H(v_i)$ in the $N$-particle sector. Assume $\langle\psi_2\mid\psi_1\rangle\ne 0$ and that both hoppings lie in the same gapped phase, either $|v_1|<1$ and $|v_2|<1$ (topological) or $|v_1|>1$ and $|v_2|>1$ (trivial).
    
    Define the reduced transition matrix and reduced density matrices by
    $$
    T_A=\operatorname{Tr}_B\left(\frac{|\psi_1\rangle\langle\psi_2|}{\langle\psi_2\mid\psi_1\rangle}\right),
    \qquad
    \rho_A^{(i)}=\operatorname{Tr}_B\left(\frac{|\psi_i\rangle\langle\psi_i|}{\langle\psi_i\mid\psi_i\rangle}\right).
    $$
    For a matrix $X$, let $S(X)=-\sum_\lambda\lambda\log\lambda$, where its eigenvalues are counted with algebraic multiplicity. Use the principal complex logarithm and the convention $0\log 0=0$.
    
    Must the averaged excess pseudo entropy satisfy
    $$
    \Delta S_{12}=\operatorname{Re} S(T_A)-\frac{S(\rho_A^{(1)})+S(\rho_A^{(2)})}{2}\le 0
    $$
    for every such $N,L,v_1,v_2,\psi_1,\psi_2$?

## Source or original work

    Pramod Kamal Kharel, Manghang Limbu, Nabaraj Khatri, Ashish Khanal, and Kiran Adhikari, Pseudo entropy and topological phases of matter, arXiv:2606.29311v1 (28 June 2026). §IV, Eq. (21) and the same-phase conjecture (p. 5), and §VI, opening paragraph on periodic chains of all sizes (p. 9).

## Definitions and assumptions

    The occupation basis is ordered by cell, with the $a_m$ mode before the $b_m$ mode. Half filling means exactly $N$ fermions in $2N$ modes. The ground-state condition minimizes the energy Rayleigh quotient over all nonzero vectors in this particle sector.
