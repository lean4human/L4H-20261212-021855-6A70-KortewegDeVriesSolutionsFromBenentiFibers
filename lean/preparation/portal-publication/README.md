# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Korteweg–de Vries solutions from regular and singular Benenti fibers

## Original statement

    Which solutions of $u_t=-\tfrac12 u_{xxx}+\tfrac32 u u_x$ are obtained from the joint Hamiltonian flows of $H$ and $K$ on regular fibers, and which are obtained on singular fibers? Determine the image in each case both in the real region and in the complex region. If $w(t,x)$ is the first configuration coordinate of a joint flow, with $x$ the time of $H$ and $t$ the time of $K$, use the reconstruction
    $$u(t,x)=2w(t,x-\tfrac12 c_1 t)-c_1.$$
    
    Give necessary and sufficient conditions for a smooth real profile $u$ on any nonempty open domain in the $(t,x)$ plane to occur at the specified integral values and in the specified region. The Lean formulation asks for the following differential characterization. Compute
    $$W=\tfrac12(u+c_1),\qquad Z=\tfrac12(3W^2-2c_1W+c_2-W_{xx}),\qquad s_u=(W,Z,Z_x-WW_x,W_x).$$
    Then the reconstructed profiles are exactly the smooth Korteweg–de Vries solutions satisfying
    $$Z_{xx}=\tfrac12 W_x^2-W^3+4WZ+c_1W^2-2c_1Z-c_2W+c_3$$
    for which $s_u$ stays on $\mathcal F_{h,f}$ in the specified region throughout the domain. In the sheared time coordinates, the corresponding phase map satisfies $\partial_x s_u=X_H(s_u)$ and $\partial_t s_u=X_K(s_u)-\tfrac12 c_1 X_H(s_u)$, where $X_G$ denotes the canonical Hamiltonian vector field of $G$.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev and Vladimir S. Matveev, Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry (2026), version one, Section Four, subsection Two, Problem Thirteen, page thirty-one.

## Definitions and assumptions

    Consider the Benenti reduction with $N=2$, $n=1$ and $m(\lambda)=1$. Let $c(\lambda)=\lambda^5+c_1\lambda^4+c_2\lambda^3+c_3\lambda^2+c_4\lambda+c_5$ have five distinct real roots. In canonical coordinates $(w,z,p,q)$ on $T^*\mathbb R^2$, define $g_1(w,z)$ and $g_2(w,z)$ by taking the remainder $g_1(w,z)\lambda+g_2(w,z)$ of $c(\lambda)$ modulo $\lambda^2+w\lambda+z$. The commuting Hamiltonians and the momentum map are
    $$H=pq+\tfrac12 wq^2+g_1,\qquad K=\tfrac12p^2+wpq+\tfrac12(w^2-z)q^2+g_2,\qquad (H,-K).$$
    Here $K=F_\infty=-f$ in the paper's notation, with $f$ denoting the second integral. For arbitrary real integral values $(h,f)$ use the common level $\mathcal F_{h,f}=\{(H,-K)=(h,f)\}$. A nonempty level is regular if the differential of $(H,-K)$ has rank two at every point of that level, and singular if it contains a point of smaller rank. The real region has $w^2-4z\ge 0$, and the complex region has $w^2-4z<0$. Both regions lie in the real phase space.
