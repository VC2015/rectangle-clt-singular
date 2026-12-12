# How Proposition H.1 is proved in V11

To control an increment over either outer interval, we first condition on the Gaussian seed, then fix one of two balanced groups. The formal proof uses the product of the two group laws. Its estimates for the other group are uniform in the fixed total, which suffices for conditioning on the entire first group. In `group_window` the common shift is the shift width times a uniform variable on $[0,1]$. The fixed point changes each coordinate at a speed between $1/2$ and $3/2$ under this shift, in the sense of finite differences. This turns the shell estimate (H.1) into the interval estimate (H.9).

Fix a unit-row Gaussian factor $A$ with any rank, $T=\sqrt t\,\mathrm{factor}(A)$, $0<t<1/2$, and $\ell>0$. For a face $i$, let $p_i(x)=\mathbb E w_i(x+TG)$. The definition `weightedCurvature` is
$$
 F_i(x,v)=\frac{(Dp_i(x)[v])^2}{p_i(x)}-D^2p_i(x)[v,v].
$$
The derivative identifications follow from `density_curve`, `hessian_curve` and `third_swap`. Equation (H.3) asks for the greatest lower bound
$$
 F_i(x,v)=\inf_{f\in C_c^\infty}\mathbb E\left[w_i(x+TG)
 \left\{\frac{2}{\ell^2}\operatorname{Var}_{\pi(x+TG)}(v+T\nabla f(G))
 +\|\nabla f(G)\|^2+\|\nabla^2 f(G)\|_{\mathrm{HS}}^2\right\}\right].
$$
The categorical variance includes the null face of value zero. Theorem `tilt_integrable` proves integrability of this cost for every smooth compactly supported test. The derivatives of a test vanish outside its compact support, and the remaining term there is bounded. No minimizer is required.

We first prove the variational identity in Step 3. Write $W(g)=w_i(x+Tg)$, $d\mu=W\,d\gamma$ for standard Gaussian $\gamma$, and $S_v(g)=D\log w_i(x+Tg)[v]$. This measure differs from the manuscript probability by the factor $p_i(x)$. In the paper this finite measure is $\nu_x$ and $S_v=\psi$. With $b_j=S_{T e_j}-g_j$ and $L=\Delta+b\cdot\nabla$, `generator_ibp` follows by applying Gaussian Stein integration to the compact flux $W\phi\,\partial_j f$. Commuting derivatives in `bochner_identity` and pulling the potential Hessian back in `model_energy` gives the squared-generator formula. The mixed term is `model_cross`. Thus for every smooth compact test, `tilt_square` proves
$$
 \mathrm{tiltCost}(f)= F_i(x,v)+\int (Lf+S_v-a_v)^2\,d\mu,\qquad
 a_v=Dp_i(x)[v]/p_i(x).
$$
In particular `curvature_lower_bound` proves $F_i(x,v)\le\mathrm{tiltCost}(f)$. This direction alone does not give $F_i\ge0$.

The concrete operator `TiltModel.L` maps the smooth core linearly into $L^2(\mu)$. Both $Lf$ and $S_v-a_v$ have zero integral by `generator_mean` and `score_mean`. The Liouville assertion `WeakConstancy m` is
$$
 u\in L^2(\mu),\qquad \int (Lf)u\,d\mu=0\quad(f\in C_c^\infty)
 \quad\Longrightarrow\quad \exists c,\quad u=c\quad\mu\text{-a.e.}
$$
Here $m$ ranges over the unit-row factors, positive scales and open time interval in `TiltLiouville`. The proof of `tilted_closure` uses this premise explicitly. Given it, `error_norm` and `score_approx_of_liouville` prove approximation of $a_v-S_v$ to arbitrary squared error. This suffices for the reverse infimum bound. Theorem `weak_constancy` proves the premise for every tilt model.

The density argument uses the Lebesgue density $w$ of $\mu$. Lean identifies this density as the product of the standard Gaussian density and $W$, verifies $\partial_jw=wb_j$, and proves local integrability of $u$. Write $a=wu$, $A=a*\varphi$, $B_j=(ab_j)*\varphi$, $U=A/w$ and $R_j=B_j-Ab_j$. For every compact smooth $\varphi$, `stationary_pde` proves $\Delta A=\mathrm{div}\,B$ by testing against $\varphi(z-\cdot)$. Thus $w\nabla U-R=\nabla A-B$ has zero divergence. Theorem `stationary_flux` gives its integral against a test gradient. Choosing the test $\chi^2 U$ and completing a square gives `cutoff_energy`,
$$
 \int \chi^2 |\nabla U|^2 w\le
 4\int U^2 |\nabla\chi|^2 w+\int \chi^2 |R|^2/w.
$$

Theorem `smooth_limit` supplies one sequence $\varphi_n$ of smooth compact kernels for which, for all smooth compact $\chi,f$ and all $j$,
$$
 \int \chi^2 |R_n|^2/w\to0,\quad
 \int U_n^2|\nabla\chi|^2 w\to\int u^2|\nabla\chi|^2 w,\quad
 \int \partial_j f\, U_n\to\int \partial_j f\,u.
$$
These are exactly the fields of `SmoothLimit`. All three integrals use Lebesgue measure. The proof uses normalized nonnegative bumps with outer radius $1/(n+1)$ and inner radius half as large. Set $M=wu^2$. Then $M$ is integrable and its smoothed versions $M_n=M*\varphi_n$ converge almost everywhere and have the same integral. Since $a^2=wM$ and $(ab_j)^2=wb_j^2M$, both squared convolutions are bounded on a fixed compact set by a constant times $M_n$. Indeed, the continuous coefficients are bounded on the closed ball enlarged by one, and `avg_control` integrates the inequality $2tx\le x^2+t^2$ against the normalized kernel with $t$ the convolution value. This control persists under division by $w$ and formation of the commutator.

The key limit argument is `moving_bound`. If $|F_n|\le G_n$ with both sequences converging almost everywhere and $\int G_n=\int G$, put $Z_n=|F_n-F|-(G_n-G)$. Then $Z_n+|Z_n|$ tends to zero and lies between zero and $4G$. Its integral bounds $\int|F_n-F|$. Ordinary dominated convergence proves the result. Applying this to the localized quadratic and linear products gives `edge_limit`, `commutator_limit` and the last pairing in `smooth_limit`. This proof needs no regularity of $u$ beyond square integrability for the tilt.

The limiting argument after these three inputs is checked. For each real $k$ and a cutoff equal to one on the support of $f$, `dual_bound` gives $k\int \partial_j f\,U\le\int f^2/w+k^2\int\chi^2|\nabla U|^2w$. The dilates `bigCut` exhaust every compact set and `cut_edge_limit` sends the edge integral for $u$ to zero. Varying $k$ then forces $\int\partial_j f\,u=0$. Finally `flat_constant` proves almost-everywhere constancy by convolving $u$ with smooth bumps and using the differentiation theorem. No density or comparison theorem has been added as an axiom.

The translation bound in `weighted_translation` compares the categorical variances at a common center. Under a displacement of relative size $a$, the weights in the variance cost $e^{2a}$ and the finite measure costs $e^{3a}$. Comparing costs at a common test function and taking the infimum gives the factor $e^{5a}$ in (H.2).

The first bound in (H.4) is a sum of absolute values for two arbitrary directions. To prove it, `mixed_face_sum` uses two copies of the face set. On the first it places the squared score multiplied by the face density and on the second the weighted curvature. Their sum is $K[v]$ by `Kformula`. The discriminant inequality `mixed_bound` controls each mixed curvature even if a diagonal curvature vanishes. Cauchy–Schwarz on the doubled set yields
$$
 \sum_j |D^2p_j[v,w]|\le\sqrt{K[v]K[w]}.
$$
The diagonal case gives the derivative bound in `third_of_mixed_sum`. Both enter `curvature_data`. The estimate `K_upper` uses an arbitrary probability convolution. The mean value bound `score_change` and the comparison `forms_stable` give (H.5) on displacements of size at most $\ell/10000$.

For Step 4 we compare the two matrix inverses at their endpoints. Write $J_x$ for the response at the unperturbed argument $x$, $w=J_xv$, $u=J_yv$ and $D_x=P_x+\tau I$. The exact identity in `resolvent_difference` is
$$
 v^\top(H_yJ_y-H_xJ_x)v=w^\top(H_y-H_x)u+
 \lambda (H_xw)^\top(D_y^{-1}-D_x^{-1})H_yu.
$$
It avoids differentiating the inverse. Theorem `local_of_curvature` then gives `RowStable` and `DriftUpper` for the same $K$ at the solved point. We use $d=1/1024$ and $B=10^7+6/\varepsilon$ where $\varepsilon=1/10000$. The resulting inequalities prove `SpatialTarget`. In V11 we use this conclusion in `revision_estimates`.

The heat defect in (H.6) is obtained by comparing inverse forms separately on each column of $HR$. In Step 5 the independent copy has two roles. It removes the linear term by centering and turns the quadratic form at the common point into a trace. In `line_error` two mean value estimates suffice. The calibration in `calibrated_error` multiplies the error $144\delta$ by at most four. The theorem `coupled_bounds` produces one continuous positive semidefinite matrix field $K$ for both inequalities at each interior time,
$$
 \sigma Q'(t)\le -|\lambda|i_t/4+576\delta k_t,\qquad
 k_t\le4i_t+4e_t+4|\mathbb E[M_t\cdot\nabla q(Y_t)]|.
$$
Here $\sigma\lambda=|\lambda|$ and $Q(t)=\mathbb E u(t,X_t)$. In the second bound the drift evaluates the gradient of $q$ at the solution. The Jacobian appears only when differentiating this vector field along a replacement segment. Theorem `flow_actual` uses $144\delta\le|\lambda|/64$ and nonnegativity of $k_t$. It eliminates $k_t$ pointwise, so the integration needs no measurable choice of matrix fields in time.

The endpoint estimate (H.10) uses `pertTest_eq` and `correction_bound`. The displacement cancels the linear term, leaving $\tau\log(1+v/\tau)-v\in[-v,0]$ for each face density $v$. The common interval bound controls both the expected sum of densities and the cost of moving the logistic test.

In Step 6 we need one integrable bound that works up to time zero. Let $m=2p$, $a_t=\ell+\sqrt t$, and let $b_{2t}$ be the logistic density at scale $\ell$ convolved with a centered Gaussian of variance $2t$. In Lean, `oneFace` is the sum of two equal logistic face weights at $x-\ell\log 2$. The identity `oneFace_shape` identifies the resulting scalar density, and `doubleFace` with argument $\sqrt t$ is $b_{2t}$. The theorem `score_fourth_conditional` proves

$$
 p_j(y)\bigl(a_t\|R^\top\nabla\log p_j(y)\|\bigr)^4
 \le (64e)^2 b_{2t}(y_j).
$$

Here the row of the matrix `faceHessian ... * factor A` is the gradient after applying the signed Gaussian factor, before dividing by $p_j$. We use the Euclidean norm of that row. The proof chooses a norming direction, so summing its components never costs a dimension factor. In Lean a square factor may have any rank. Appending zero columns to a smaller factor leaves the Gaussian law and this norm unchanged.

For $x=v\cdot G$, `jensen_projection` integrates $4b^3x-3b^4\le x^4$ with weight $w_j(y+\sqrt t RG)$. The choice of $b$ is the weighted mean given by `projected_stein`. Write $v=\alpha u_j+q$ with $q\perp u_j$. The lemma `orthogonal_remainder` controls $q$ and `conditional_fourth` factors the residual fourth moment from the coordinate density. It treats a vanishing residual separately. The formal proof uses independence and integration instead of introducing a conditional probability kernel. The coarse fourth moment bound in `residual_fourth` follows from the Gaussian moment generating function.

Now let $U=Y_{tj}$ and $W(x)=1+(x/a_t)^2$. Theorem `coordinate_window` obtains the interval bound for $U$ by exhaustively truncating the other coordinates. The layer cake estimate `inverse_window` gives $\mathbb E(1/W(U))\le C\kappa a_t$. The widening inequality `doubleFace_decay` and `oneFace_average` yield $\mathbb E[W(U)b_{2t}(U)]\le C\kappa$. Theorem `root_mass_window` applies Cauchy–Schwarz under the coordinate law. After summation, `cs_error` gives $e_t\le Cm\kappa\sqrt\tau\,t^{-3/4}$ at positive times. The endpoint at zero is harmless in `fourth_integral`,
$$
 \int_b^c e_t\,dt\le Cm\kappa\sqrt\tau\,c^{1/4}.
$$
The paper's parameter choices imply $\beta\tau=m^{-60}$ and $\sqrt c\le\beta m^3$. Hence $m^2\tau\sqrt c\le m^{-55}$ and `unified_regularization` bounds this integral by $C\kappa$ on either interval.

Step 7 uses the ridge estimate (H.12) with random thresholds. The manuscript differentiates the conditional survival functions of two independent thresholds and uses the disjoint sectors of Section B.6. The formal proof applies the corresponding coarea and outward tube results from the pinned public library directly. To apply the v1 coarea theorem `positiveGammaSoftOrderedPairMass_eq_gamma`, fix the full displaced score vector $y$. Use zero as the Gaussian base point and $-y$ as the offsets after reindexing. In `edge_inner` the v1 outward tube lies in a window of width $\sqrt t/\Lambda(G)$ in score space. By `window_average`, integration against the score law absorbs one power of the radius. The v1 first moment of the radius costs only $O(\sqrt L)$. Theorem `smooth_ridge_estimate` uses this bound for every probability law satisfying `WindowBound`, including singular laws. The shifted thresholds are absolutely continuous even when that law has atoms in some directions. The coarea proof works directly with parallel and opposite normals. The earlier `weighted_ridge` for an ambient base law remains available separately.

The drift decomposition (H.11) requires simultaneous control of all pairs. The theorem `pair_maximum` bounds
$$
 Z=\max_{i,j}\frac{|v_i+v_j|}{a_{ij}},\qquad
 a_{ij}=\frac{\sqrt{1+\rho_{ij}}}{\sqrt L}+4\delta
$$
under each group law. Symmetry gives the same maximum over $i\le j$. The diagonal controls each coordinate, and the additive $4\delta$ covers opposite normals. In the paper we bound $\mathbb E Z$ by taking a logarithm. Lean first uses `group_pair_mgf` and `group_envelope` to dominate $Z$ by
$$
 6L+e^{-6L}\sum_{i,j}\left(e^{(v_i+v_j)/a_{ij}}+e^{-(v_i+v_j)/a_{ij}}\right).
$$
Its expectation is at most $7L$. With one group fixed, `abs_inner_bound` and `group_absolute_bound` combine the ridge and window estimates. The definition `absShift` takes the absolute value before averaging over the common shift, and `absoluteDrift` then averages over the masked sum. By the product law and `group_absolute_split`, `integrated_absolute_drift` proves
$$
 \int_b^c\mathbb E\left|M_t\cdot\nabla q(Y_t)\right|\,dt\le C\kappa L.
$$
The integral includes $b=0$. We use `mean_le_absolute` only after this stronger estimate is available. Both integrals enter `revision_estimates`. The theorem `revision_H1` takes the tilted variational identity as a premise. In `Unconditional.lean`, `appendix_H1` discharges that premise using `tilt_identity` proved for the actual tilted law. The main theorem and transfers then follow without a comparison hypothesis. The dependency tests in `CheckRoute.lean` verify this use of the revised estimates. There are no outstanding proof obligations for the 33 mapped statements. The comparison between TeX and the formal types remains a mathematical review.
