import CnCurveError

/-!
Lemma 2.1, first sentence, Appendix A lines 2680–2698. Positive velocity in a suitable coordinate is required only on a short interval. The right endpoint of the coincidence set then propagates equality along the whole closed time segment.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

open Coarse

variable {m f : Fn} {C T a b c A r : ℝ} {X P Y Q : ℝ → Plane} {O : Frame}

theorem integrated_slope (hm : Bounds m C) (hd : ContDiff ℝ 1 m)
    (h : Mollified m A r f) (hr : 1 ≤ r) (hx : Curve m T X P) (hy : Curve m T Y Q)
    (ha : 0 ≤ a) (hb : b ≤ T) (ht : a ≤ b) (hc : 0 < c)
    (hp : ∀ t ∈ Icc a b, c ≤ projection O (speedOf m X P t))
    (hq : ∀ t ∈ Icc a b, c ≤ projection O (speedOf m Y Q t)) :
    (∫ s in a..b, slopeCost f C X Y s) ≤
      ((b-a)*speedCost C+2*(b-a+A/c))*r := by
  obtain ⟨M,_,hM⟩ := size_bounded h.regular
  have hs : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hg := cost_integral h.graph (size_cont h.regular) hM (zero_lt_one.trans_le hr) ht hc
    hx.xcont hy.xcont (speed_cont hm hd hx) (speed_cont hm hd hy)
    (fun t ht ↦ hx.dx t (hs ht)) (fun t ht ↦ hy.dx t (hs ht)) hp hq
  have hi := (cost_cont (size_cont h.regular) hx.xcont hy.xcont hM).intervalIntegrable
    (μ := volume) a b
  unfold slopeCost
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  have hC := hm.cp
  have hv : 0 ≤ speedCost C := by unfold speedCost; positivity
  nlinarith only [hg,mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) hv) (sub_nonneg.mpr hr)]

theorem same_axis (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (h : Admits m)
    (hx : Curve m T X P) (hy : Curve m T Y Q)
    (ha : 0 ≤ a) (hb : b ≤ T) (ht : a ≤ b) (hc : 0 < c)
    (hp : ∀ t ∈ Icc a b, c ≤ projection O (speedOf m X P t))
    (hq : ∀ t ∈ Icc a b, c ≤ projection O (speedOf m Y Q t))
    (h₀ : X a = Y a) (h₁ : P a = Q a) :
    X b = Y b ∧ P b = Q b := by
  obtain ⟨A,hA,hu⟩ := h
  have hB : 0 ≤ (b-a)*2*A :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (by norm_num)) hA.le
  apply dist_zero
  apply exp_cancel (B := (b-a)*speedCost C+2*(b-a+A/c)) hB
  intro r hr
  obtain ⟨f,hf⟩ := hu r hr
  have he := integrated_slope hm hd hf hr hx hy ha hb ht hc hp hq
  exact (compare_curves hm hd hf hA hx hy ha hb ht h₀ h₁).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (mul_nonneg hB (rate_pos _).le))

theorem quotient_positive (hm : Bounds m C) (hx : Curve m T X P) (ha : a ∈ Icc 0 T) :
    0 < ‖speedOf m X P a‖ := by
  have he : 0 < ‖P a‖ := by
    have h₁ := hx.mass a ha
    nlinarith [hm.pos (X a),norm_nonneg (P a)]
  have hp := hm.pos (X a)
  rw [speedOf,Coarse.velocity,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  positivity

theorem next_point (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (h : Admits m)
    (hx : Curve m T X P) (hy : Curve m T Y Q)
    (ha : 0 ≤ a) (hb : b ≤ T) (ht : a < b) (h₀ : X a = Y a) (h₁ : P a = Q a) :
    ∃ s ∈ Ioc a b, X s = Y s ∧ P s = Q s := by
  obtain ⟨O,hO⟩ := positive_axis (quotient_positive hm hx ⟨ha,ht.le.trans hb⟩)
  let c := projection O (speedOf m X P a)/2
  have hc : 0 < c := half_pos hO
  have hₓ : c < projection O (speedOf m X P a) := half_lt_self hO
  have hᵧ : c < projection O (speedOf m Y Q a) := by
    simpa only [speedOf,h₀,h₁] using hₓ
  have hx' := (projection O).continuous.comp (speed_cont hm hd hx)
  have hy' := (projection O).continuous.comp (speed_cont hm hd hy)
  have hh : ∀ᶠ t in 𝓝 a, c < projection O (speedOf m X P t) ∧
      c < projection O (speedOf m Y Q t) :=
    (hx'.continuousAt.eventually (Ioi_mem_nhds hₓ)).and
      (hy'.continuousAt.eventually (Ioi_mem_nhds hᵧ))
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp hh
  let s := min b (a+δ/2)
  have hs : a < s := lt_min ht (by linarith)
  have he : s ≤ b := min_le_left _ _
  have hg (t : ℝ) (ht' : t ∈ Icc a s) : t ∈ Metric.ball a δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht'.1)]
    linarith [ht'.2,show s ≤ a+δ/2 from min_le_right _ _]
  refine ⟨s,⟨hs,he⟩,same_axis (O := O) hm hd h hx hy ha (he.trans hb) hs.le hc
    (fun t ht' ↦ (hu (hg t ht')).1.le) (fun t ht' ↦ (hu (hg t ht')).2.le) h₀ h₁⟩

theorem curve_unique (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (h : Admits m)
    (hx : Curve m T X P) (hy : Curve m T Y Q)
    (h₀ : X 0 = Y 0) (h₁ : P 0 = Q 0) (b : ℝ) (hb : b ∈ Icc 0 T) :
    X b = Y b ∧ P b = Q b := by
  let S := Icc 0 b ∩ ({t | X t=Y t} ∩ {t | P t=Q t})
  have hs : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_eq hx.xcont hy.xcont).inter (isClosed_eq hx.pcont hy.pcont))
  have hₙ : S.Nonempty := ⟨0,⟨le_rfl,hb.1⟩,h₀,h₁⟩
  obtain ⟨a,ha,hmax⟩ := hs.exists_isMaxOn hₙ continuous_id.continuousOn
  rcases ha.1.2.eq_or_lt with he|he
  · rw [← he]
    exact ha.2
  obtain ⟨s,hs,hp,hq⟩ := next_point hm hd h hx hy ha.1.1 hb.2 he ha.2.1 ha.2.2
  exact False.elim ((not_lt.mpr (show s ≤ a from hmax
    (show s ∈ S from ⟨⟨ha.1.1.trans hs.1.le,hs.2⟩,hp,hq⟩))) hs.1)

theorem unit_unique (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (h : Admits m) :
    UniqueArc m := by
  intro T hT X P Y Q hx hy h₀ h₁ t ht
  obtain ⟨X',P',hx',he⟩ := hx.lift hT hm hd
  obtain ⟨Y',Q',hy',hf⟩ := hy.lift hT hm hd
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hp : X' 0=Y' 0 := (he 0 hz).1.trans (h₀.trans (hf 0 hz).1.symm)
  have hq : P' 0=Q' 0 := (he 0 hz).2.trans (h₁.trans (hf 0 hz).2.symm)
  have hxy := curve_unique hm hd h hx' hy' hp hq t ht
  rw [(he t ht).1,(he t ht).2,(hf t ht).1,(hf t ht).2] at hxy
  exact hxy

theorem sobolev_unit_unique (hi : Inversion) (hP : Plancherel) (hS : PartialSchwartz)
    (hd : Differentiation) (hc : Convolution) (hD : SmoothDerivative)
    (hE : Embedding) (hC : Composition) {ρ : Fn} {R M : ℝ}
    (hρ : Bump ρ) (hm : Bounds m C) (hcm : Continuous m)
    (hf : flatOutside m R) (h₅ : Hfive (contrast m) M) : UniqueArc m := by
  obtain ⟨h₁,h₂⟩ := admits_of_sobolev hi hP hS hd hc hD hE hC hρ hcm hm.pos hf h₅
  exact unit_unique hm h₁ h₂

#print axioms integrated_slope
#print axioms same_axis
#print axioms quotient_positive
#print axioms next_point
#print axioms curve_unique
#print axioms unit_unique
#print axioms sobolev_unit_unique

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
