import Mathlib

/-!
# High-frequency instability and the concentration construction

Line references are to the source/main.tex snapshot with SHA-256 prefix cfca6635.
No propagation or geodesic ray transform result is asserted here. The inputs of each
conditional result specify what is still required from the analysis.
-/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate

namespace Helmholtz.Instability

/-! ## The generator (2489–2598) -/

section Unitary
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
    [StarModule ℝ A] [ContinuousStar A]

/-- Skew-adjointness by differentiating S* S = 1 in a normed star algebra. -/
theorem skew_generator {S : ℝ → A} {b : ℝ} {d : A}
    (hd : HasDerivAt S d b)
    (hu : ∀ᶠ x in 𝓝 b, star (S x) * S x = 1) :
    star (star (S b) * d) = -(star (S b) * d) := by
  have h : HasDerivAt (fun _ : ℝ => (1 : A)) (star d * S b + star (S b) * d) b := by
    refine (hd.star.mul hd).congr_of_eventuallyEq ?_
    filter_upwards [hu] with x hx using hx.symm
  have hz := h.unique (hasDerivAt_const b (1 : A))
  rw [star_mul, star_star]
  exact eq_neg_of_add_eq_zero_left hz

/-- Line 2503. Reflection of the parameter and adjunction produce two minus
signs. This identity is in the normed algebra, before passing to the HS ideal. -/
theorem relative_derivative {S : ℝ → A} {b : ℝ} {dp dm : A}
    (hp : HasDerivAt S dp b) (hm : HasDerivAt S dm (-b))
    (hu : ∀ᶠ x in 𝓝 (-b), star (S x) * S x = 1)
    (hp' : S b * star (S b) = 1) (hm' : S (-b) * star (S (-b)) = 1) :
    HasDerivAt (fun x => S x * star (S (-x)))
      (S b * (star (S b) * dp + star (S (-b)) * dm) * star (S (-b))) b := by
  have hd : HasDerivAt (fun x => S (-x)) (-dm) b := by
    simpa [Function.comp_def] using hm.scomp b (hasDerivAt_id b).neg
  have hsk := skew_generator hm hu
  rw [star_mul, star_star] at hsk
  have he : star (-dm) = star (S (-b)) * dm * star (S (-b)) := by
    calc
      star (-dm) = -(star dm * S (-b)) * star (S (-b)) := by
        rw [star_neg, neg_mul, mul_assoc, hm', mul_one]
      _ = _ := by rw [hsk, neg_neg]
  have eq : S b * (star (S b) * dp + star (S (-b)) * dm) * star (S (-b)) =
      dp * star (S (-b)) + S b * star (-dm) := by
    rw [he, mul_add, ← mul_assoc (S b) (star (S b)) dp, hp', one_mul, add_mul,
      mul_assoc (S b)]
  rw [eq]
  exact hp.mul hd.star

theorem iterated_adjoint (S : ℝ → A) (i : ℕ) :
    iteratedDeriv i (fun b => star (S b)) = fun b => star (iteratedDeriv i S b) := by
  induction i with
  | zero => funext x; simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact deriv.star

/-- Lines 2590–2592. The two derivative orders add to j+1, forcing one odd
factor. This version estimates the algebra norm. The corresponding HS ideal
product estimate must be applied when one factor is only bounded. -/
theorem leibniz_generator (S : ℝ → A) (j : ℕ) (hj : j % 2 = 0)
    (hf : ContDiffAt ℝ j (fun b => star (S b)) 0)
    (hg : ContDiffAt ℝ j (deriv S) 0)
    (hstar : ∀ x : A, ‖star x‖ = ‖x‖)
    {P ε : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε)
    (hpoly : ∀ i ≤ j+1, ‖iteratedDeriv i S 0‖ ≤ P)
    (hodd : ∀ i ≤ j+1, i % 2 = 1 → ‖iteratedDeriv i S 0‖ ≤ ε) :
    ‖iteratedDeriv j ((fun b => star (S b)) * deriv S) 0‖ ≤
      (∑ i ∈ Finset.range (j+1), ‖(j.choose i : A)‖) * (P * ε) := by
  rw [iteratedDeriv_mul hf hg, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [iterated_adjoint, ← iteratedDeriv_succ']
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _)).trans ?_)
  rw [hstar, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases ho : i % 2 = 1
  · rw [mul_comm P ε]
    exact mul_le_mul (hodd i (by omega) ho) (hpoly (j-i+1) (by omega)) (norm_nonneg _) hε
  · exact mul_le_mul (hpoly i (by omega)) (hodd (j-i+1) (by omega) (by omega)) (norm_nonneg _) hP

end Unitary

section Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lines 2523–2525. Explicit Grönwall estimate for one variation with a
polynomial forcing term. K is the uniform coefficient bound, independent of N. -/
theorem flow_variation {v v' : ℝ → E} {N K C T t : ℝ} (l : ℕ)
    (hK : 0 < K) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hc : ContinuousOn v (Icc 0 T))
    (hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt v (v' s) (Ici s) s)
    (h0 : ‖v 0‖ ≤ C * N^l)
    (hb : ∀ s ∈ Ico 0 T, ‖v' s‖ ≤ K * ‖v s‖ + C * N^l)
    (ht : t ∈ Icc 0 T) :
    ‖v t‖ ≤ (C * Real.exp (K*T) + C / K * (Real.exp (K*T)-1)) * N^l := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd h0 hb t ht
  rw [gronwallBound_of_K_ne_0 hK.ne', sub_zero] at h
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK.le)
  refine h.trans ?_
  calc
    _ ≤ C * N^l * Real.exp (K*T) + C * N^l / K * (Real.exp (K*T)-1) :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
        (mul_le_mul_of_nonneg_left (sub_le_sub_right he 1) (by positivity))
    _ = _ := by ring

/-- Lines 2561–2566. The choice r = m+4 absorbs both field losses,
including derivative allocations with j₁+j₂ strictly smaller than m. -/
theorem absorb_field_losses {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    {m i j : ℕ} (hs : i+j ≤ m) :
    (h^(i+1))⁻¹ * h^(m+4) * (h^(j+1))⁻¹ ≤ h^2 := by
  have he : h^(m+4) = h^(i+1) * h^(j+1) * h^2 * h^(m-(i+j)) := by
    rw [← pow_add, ← pow_add, ← pow_add, show i+1+(j+1)+2+(m-(i+j)) = m+4 by omega]
  rw [he]
  calc
    _ = h^2 * h^(m-(i+j)) := by field_simp
    _ ≤ h^2 := mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hh.le hh')

/-- Lines 2575–2583. From the two HS estimates to the k^(3/2) bound.
The exponent of N is the same L on both inputs after taking their maximum. -/
theorem generator_growth {k N C G : ℝ} (L : ℕ) (hk : 1 ≤ k)
    (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hG : G ≤ k^2 * (C * k^(-(1/2 : ℝ)) * N^L + C * k^(-(2 : ℝ)) * N^L)) :
    G ≤ 2*C * k^(3/2 : ℝ) * N^L := by
  have hp : 0 < k := by linarith
  have hle := Real.rpow_le_rpow_of_exponent_le hk (by norm_num : -(2:ℝ) ≤ -(1/2 : ℝ))
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC)
    (pow_nonneg hN L)
  have he : k^2 * k^(-(1/2 : ℝ)) = k^(3/2 : ℝ) := by
    calc
      _ = k^(2 : ℝ) * k^(-(1/2 : ℝ)) := by norm_num
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  refine hG.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (sq_nonneg k)).trans_eq ?_)
  rw [← he]
  ring

/-- Symmetric evaluation of the derivative, used at 2593–2596. -/
theorem symmetric_jet (B : ℝ → E) (j : ℕ) (x : ℝ)
    (hp : ContDiffAt ℝ j B x) (hm : ContDiffAt ℝ j B (-x)) :
    iteratedDeriv j (B + (fun y => B (-y))) x =
      iteratedDeriv j B x + (-1 : ℝ)^j • iteratedDeriv j B (-x) := by
  have hd : ContDiffAt ℝ j (fun y => B (-y)) x :=
    hm.comp x (contDiffAt_id.neg)
  rw [iteratedDeriv_add hp hd, iteratedDeriv_comp_neg]

/-- Taylor estimate on a normed vector space. Take n = 2R-1 and let E be
the real normed space underlying the Hilbert–Schmidt operators. -/
theorem symmetric_taylor (B : ℝ → E) (n : ℕ) {a x ε M : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hx : x ∈ Icc 0 a)
    (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hs : ∀ j ≤ n+1, ∀ t ∈ Icc (-a) a, ContDiffAt ℝ j B t)
    (hjets : ∀ j ≤ n, j % 2 = 0 → ‖iteratedDeriv j B 0‖ ≤ ε)
    (htop : ∀ t ∈ Icc (-a) a, ‖iteratedDeriv (n+1) B t‖ ≤ M) :
    ‖B x + B (-x)‖ ≤ (↑(n+1 : ℕ) : ℝ) * (2*ε) +
      2*M * a^(n+1) / (n.factorial : ℝ) := by
  let F := B + (fun y => B (-y))
  have hp : ∀ t ∈ Icc 0 a, t ∈ Icc (-a) a := fun t ht =>
    ⟨by linarith [ht.1], ht.2⟩
  have hm : ∀ t ∈ Icc 0 a, -t ∈ Icc (-a) a := fun t ht =>
    ⟨neg_le_neg ht.2, by linarith [ht.1]⟩
  have smooth : ∀ j ≤ n+1, ∀ t ∈ Icc 0 a, ContDiffAt ℝ j F t := by
    intro j hj t ht
    have hd : ContDiffAt ℝ j (fun y => B (-y)) t :=
      (hs j hj _ (hm t ht)).comp t (contDiffAt_id.neg)
    exact (hs j hj t (hp t ht)).add hd
  have jet : ∀ j ≤ n+1, ∀ t ∈ Icc 0 a, iteratedDerivWithin j F (Icc 0 a) t =
      iteratedDeriv j B t + (-1 : ℝ)^j • iteratedDeriv j B (-t) := by
    intro j hj t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha) (smooth j hj t ht) ht]
    exact symmetric_jet B j t (hs j hj t (hp t ht)) (hs j hj _ (hm t ht))
  have two {v w : E} {r : ℝ} (j : ℕ) (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
      ‖v + (-1 : ℝ)^j • w‖ ≤ 2*r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    linarith
  have hd : ∀ t ∈ Icc 0 a, ‖iteratedDerivWithin (n+1) F (Icc 0 a) t‖ ≤ 2*M := by
    intro t ht
    rw [jet _ le_rfl t ht]
    exact two _ (htop t (hp t ht)) (htop _ (hm t ht))
  have hc : ContDiffOn ℝ (n+1 : ℕ) F (Icc 0 a) :=
    fun t ht => (smooth _ le_rfl t ht).contDiffWithinAt
  have htay := taylor_mean_remainder_bound (n := n) ha.le hc hx hd
  rw [sub_zero] at htay
  have hrem : ‖F x - taylorWithinEval F n (Icc 0 a) 0 x‖ ≤
      2*M * a^(n+1) / (n.factorial : ℝ) :=
    htay.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (by positivity))
      (by positivity))
  have hpol : ‖taylorWithinEval F n (Icc 0 a) 0 x‖ ≤
      (↑(n+1 : ℕ) : ℝ) * (2*ε) := by
    rw [taylor_within_apply, sub_zero]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range (n+1), 2*ε := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hjet : ‖iteratedDerivWithin j F (Icc 0 a) 0‖ ≤ 2*ε := by
          rw [jet j (by omega) 0 ⟨le_rfl, ha.le⟩, neg_zero]
          by_cases hev : j % 2 = 0
          · exact two _ (hjets j hj' hev) (hjets j hj' hev)
          · have ho : Odd j := Nat.odd_iff.mpr (by omega)
            rw [ho.neg_one_pow, neg_one_smul, add_neg_cancel, norm_zero]
            positivity
        have hfac : 1 ≤ (j.factorial : ℝ) := by exact_mod_cast (show 1 ≤ j.factorial from Nat.factorial_pos j)
        have hinv : (j.factorial : ℝ)⁻¹ ≤ 1 := by
          rw [inv_eq_one_div]
          exact (div_le_one (by linarith)).mpr hfac
        have hx0 := hx.1
        have hcoeff : (j.factorial : ℝ)⁻¹ * x^j ≤ 1 :=
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx0 (hx.2.trans ha'))).trans hinv
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans hjet
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change ‖F x‖ ≤ _
  let T := taylorWithinEval F n (Icc 0 a) 0 x
  calc
    _ = ‖T + (F x - T)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hpol hrem)

/-- Lines 2505–2509 and 2593–2598. D is the relative scattering operator
minus I, expressed in the HS space. The derivative inequality is a separate
HS ideal hypothesis. Grönwall at coefficient zero integrates the speed bound. -/
theorem relative_remainder (B D D' : ℝ → E) (n : ℕ) {a ε M : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hs : ∀ j ≤ n+1, ∀ t ∈ Icc (-a) a, ContDiffAt ℝ j B t)
    (hjets : ∀ j ≤ n, j % 2 = 0 → ‖iteratedDeriv j B 0‖ ≤ ε)
    (htop : ∀ t ∈ Icc (-a) a, ‖iteratedDeriv (n+1) B t‖ ≤ M)
    (hc : ContinuousOn D (Icc 0 a)) (hD : D 0 = 0)
    (hd : ∀ t ∈ Ico 0 a, HasDerivWithinAt D (D' t) (Ici t) t)
    (speed : ∀ t ∈ Ico 0 a, ‖D' t‖ ≤ ‖B t + B (-t)‖) :
    ‖D a‖ ≤ ((↑(n+1 : ℕ) : ℝ) * (2*ε) + 2*M * a^(n+1) / (n.factorial : ℝ)) * a := by
  let W := (↑(n+1 : ℕ) : ℝ) * (2*ε) + 2*M * a^(n+1) / (n.factorial : ℝ)
  have bound : ∀ t ∈ Ico 0 a, ‖D' t‖ ≤ 0 * ‖D t‖ + W := by
    intro t ht
    rw [zero_mul, zero_add]
    exact (speed t ht).trans (symmetric_taylor B n ha ha' ⟨ht.1, ht.2.le⟩ hε hM hs hjets htop)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
    (show ‖D 0‖ ≤ 0 by rw [hD, norm_zero]) bound a ⟨ha.le, le_rfl⟩
  simpa only [gronwallBound_K0, sub_zero, zero_add] using h

/-- k^(-1/2) from the far-field normalization and k^(3/2) from the
generator leave precisely a linear loss in k, independent of n. -/
theorem far_field_remainder {e Z A C k N a ε : ℝ} (n L : ℕ)
    (hk : 1 ≤ k) (hN : 0 ≤ N) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hdata : e ≤ A * k^(-(1/2 : ℝ)) * Z)
    (hZ : Z ≤ ((↑(n+1 : ℕ) : ℝ) * (2*ε) +
      2*(C * k^(3/2 : ℝ) * N^L) * a^(n+1) / (n.factorial : ℝ)) * a) :
    e ≤ (2*A * (↑(n+1 : ℕ) : ℝ)) * ε + 2*A*C * k * a^(n+2) * N^L := by
  have hk0 : 0 < k := by linarith
  have hk1 := Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num : -(1/2 : ℝ) ≤ 0)
  have hk2 : k^(-(1/2 : ℝ)) * k^(3/2 : ℝ) = k := by
    rw [← Real.rpow_add hk0]
    norm_num
  have hf : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n)
  let W := (↑(n+1 : ℕ) : ℝ) * (2*ε)
  let T := 2 * (C * k^(3/2 : ℝ) * N^L) * a^(n+1)
  have hT : 0 ≤ T := by unfold T; positivity
  have hz : Z ≤ (W + T)*a := hZ.trans <| mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_self hT hf)) ha
  refine hdata.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_)
  have hsmall : k^(-(1/2 : ℝ)) * a ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) ha').trans hk1
  calc
    _ = A * W * (k^(-(1/2 : ℝ)) * a) +
        2*A*C * (k^(-(1/2 : ℝ)) * k^(3/2 : ℝ)) * a^(n+2) * N^L := by
          unfold T
          rw [pow_succ a (n+1)]
          ring
    _ ≤ _ := by
      rw [hk2]
      refine add_le_add ?_ le_rfl
      refine (mul_le_of_le_one_right (show 0 ≤ A * W by unfold W; positivity) hsmall).trans_eq ?_
      unfold W
      ring

end Variation

#print axioms skew_generator
#print axioms relative_derivative
#print axioms iterated_adjoint
#print axioms leibniz_generator
#print axioms flow_variation
#print axioms absorb_field_losses
#print axioms generator_growth
#print axioms symmetric_jet
#print axioms symmetric_taylor
#print axioms relative_remainder
#print axioms far_field_remainder

end Helmholtz.Instability

end
