import CommonDisk

/-!
Proposition 3.3, lines 681–698. The two actual harmonic data and the
value at zero of their complex bilinear pairing. We use closed B₇ for
the initial L² representative to avoid any reliance on pointwise
boundary values of second derivatives of the test.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate
open Helmholtz.WaveWindow.FirstWave Helmholtz.WaveWindow.FirstWave.PlanarTests
open Helmholtz.Nontrapping Helmholtz.Continuation.Original.Sobolev

namespace Helmholtz.WaveWindow.FirstWave.CommonDisk

abbrev Exponent := Point →L[ℝ] ℂ
def plane (A : Exponent) (x : Point) := Complex.exp (A x)

theorem plane_cont (A : Exponent) : Continuous (plane A) := by unfold plane; fun_prop

theorem plane_deriv (A : Exponent) (x e : Point) (t : ℝ) :
    HasDerivAt (fun s : ℝ => plane A (x+s • e)) (A e * plane A (x+t • e)) t := by
  have hpath : HasDerivAt (fun s : ℝ => x+s • e) e t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add x
  have ha : HasDerivAt (fun s : ℝ => A (x+s • e)) (A e) t :=
    A.hasFDerivAt.comp_hasDerivAt t hpath
  simpa only [plane, mul_comm] using ha.cexp

theorem plane_int (A : Exponent) {f : Field} (hc : Continuous f)
    (hs : ∀ x, 7 < ‖x‖ → f x = 0) : Integrable (fun x => conj (f x)*plane A x) := by
  apply disk_integrable ((conjugate.continuous.comp hc).mul (plane_cont A))
  intro x hx
  change conj (f x) * plane A x = 0
  rw [hs x hx, map_zero, zero_mul]

/-- C. Move one coordinate derivative onto a non-compact exponential.
The test, not the exponential, supplies compact support. -/
theorem transfer_dir (A : Exponent) (e : Point) {f : Field}
    (hf : Differentiable ℝ f) (hd : Continuous (dir e f))
    (hs : ∀ x, 7 < ‖x‖ → f x = 0) :
    (∫ x, conj (dir e f x) * plane A x) = -(A e * ∫ x, conj (f x)*plane A x) := by
  have hi := plane_int A hf.continuous hs
  have hj := plane_int A hd (fun _ hx => dir_off e hs hx)
  have h : (∫ x, conj (dir e f x)*plane A x + A e * (conj (f x)*plane A x)) = 0 := by
    refine integral_direction_zero e hi ?_ (hj.add (hi.const_mul _)) ?_
    · exact ((conjugate.continuous.comp hd).mul (plane_cont A)).add
        (continuous_const.mul ((conjugate.continuous.comp hf.continuous).mul (plane_cont A)))
    · intro x t
      have hc : HasDerivAt (fun s : ℝ => conj (f (x+s • e)))
          (conj (dir e f (x+t • e))) t :=
        conjugate.hasFDerivAt.comp_hasDerivAt t (line_deriv hf x e t)
      convert! hc.mul (plane_deriv A x e t) using 1 <;> ring
  rw [integral_add hj (hi.const_mul _), integral_const_mul] at h
  exact eq_neg_of_add_eq_zero_left h

theorem transfer_twice (A : Exponent) {e : Point} {f : Field} (hf : Regular e f) :
    (∫ x, conj (dir e (dir e f) x) * plane A x) =
      A e ^ 2 * (∫ x, conj (f x)*plane A x) := by
  rw [transfer_dir A e hf.2.1 hf.2.2.1 (fun _ hx => dir_zero hf hx),
    transfer_dir A e hf.1 hf.2.1.continuous (fun x hx => hf.2.2.2 x hx.le)]
  ring

def closedSeven := Metric.closedBall (0 : Point) 7

theorem closed_mem {f : Field} (hc : Continuous f) :
    MemLp (closedSeven.indicator f) 2 volume := by
  have hs : MeasurableSet closedSeven := measurableSet_closedBall
  have hi : Integrable (closedSeven.indicator f) := (integrable_indicator_iff hs).mpr
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have h₂ : Integrable (closedSeven.indicator (fun x => ‖f x‖^2)) :=
    (integrable_indicator_iff hs).mpr
      ((hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
  apply h₂.congr
  filter_upwards with x
  by_cases h : x ∈ closedSeven <;> simp [h]

def datum (A : Exponent) : Space := (closed_mem (plane_cont A)).toLp _
def oneSeven : Space := (closed_mem (show Continuous (fun _ : Point => (1:ℂ)) from
  continuous_const)).toLp _

theorem datum_ae (A : Exponent) :
    (fun x => datum A x) =ᵐ[volume] closedSeven.indicator (plane A) :=
  (closed_mem (plane_cont A)).coeFn_toLp

theorem datum_bound (A : Exponent) {r : ℝ}
    (hr : ∀ x, ‖A x‖ ≤ r*‖x‖/2) (hr' : 0 ≤ r) :
    ‖datum A‖ ≤ Real.exp (7*r/2) * ‖oneSeven‖ := by
  let C := Real.exp (7*r/2)
  have hC : 0 < C := Real.exp_pos _
  have ho : (fun x => oneSeven x) =ᵐ[volume] closedSeven.indicator (fun _ => (1:ℂ)) :=
    (closed_mem (show Continuous (fun _ : Point => (1:ℂ)) from continuous_const)).coeFn_toLp
  calc
    _ ≤ ‖(C : ℂ) • oneSeven‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [datum_ae A, Lp.coeFn_smul (C : ℂ) oneSeven, ho] with x hx hs h
      rw [hx, hs, Pi.smul_apply, h, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC]
      by_cases hm : x ∈ closedSeven
      · have h₇ : ‖x‖ ≤ 7 := by simpa [closedSeven, Metric.mem_closedBall] using hm
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, norm_one, mul_one, plane,
          Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
          ((hr x).trans (by nlinarith [mul_le_mul_of_nonneg_left h₇ hr'])))
      · simp [hm]
    _ = _ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC] <;> rfl

theorem datum_harmonic (A : Exponent) (hA : A (axis 0)^2 + A (axis 1)^2 = 0)
    (f : Sample) : inner ℂ (lap f) (datum A) = 0 := by
  have h₀ := regular_axis f 0
  have h₁ := regular_axis f 1
  have i₀ := plane_int A h₀.2.2.1
    (fun x hx => dir_off (axis 0) (fun _ h => dir_zero h₀ h) hx)
  have i₁ := plane_int A h₁.2.2.1
    (fun x hx => dir_off (axis 1) (fun _ h => dir_zero h₁ h) hx)
  calc
    _ = ∫ x, conj (negLap f.val x) * plane A x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [lap_ae f, datum_ae A] with x hx hy
      rw [hx, hy]
      by_cases h : x ∈ closedSeven
      · rw [Set.indicator_of_mem h]
        simp only [RCLike.inner_apply', mul_comm]
      · have ho : 7 < ‖x‖ := by simpa [closedSeven, Metric.mem_closedBall] using h
        simp [lap_zero f.property ho]
    _ = 0 := by
      simp only [negLap, d₀, d₁, map_neg, map_add, neg_mul, add_mul]
      rw [integral_neg, integral_add i₀ i₁, transfer_twice A h₀, transfer_twice A h₁,
        ← add_mul, hA, zero_mul, neg_zero]

def coord : Exponent := ⟨chart.toLinearEquiv.toLinearMap, chart.continuous⟩

theorem coord_square : coord (axis 0)^2 + coord (axis 1)^2 = 0 := by
  let a := chart (axis 0)
  let b := chart (axis 1)
  have ha : ‖a‖ = 1 := (chart.norm_map _).trans (axis_norm 0)
  have hb : ‖b‖ = 1 := (chart.norm_map _).trans (axis_norm 1)
  have ho : inner ℝ a b = 0 := by
    unfold a b
    rw [chart.inner_map_map, PiLp.inner_apply, Fin.sum_univ_two]
    simp [axis]
  have h₀ : (b * conj a).re = 0 := by simpa only [Complex.inner, mul_comm] using ho
  have hr := Complex.re_eq_add_conj (b * conj a)
  rw [h₀, Complex.ofReal_zero, map_mul, starRingEnd_self_apply] at hr
  have hsum : b * conj a + conj b * a = 0 :=
    (div_eq_zero_iff.mp hr.symm).resolve_right (by norm_num)
  have ha' : a * conj a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; norm_num
  have hb' : b * conj b = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]; norm_num
  change a^2 + b^2 = 0
  calc
    _ = b^2 * (a*conj a) + a^2 * (b*conj b) := by rw [ha', hb']; ring
    _ = a*b * (b*conj a + conj b*a) := by ring
    _ = 0 := by rw [hsum, mul_zero]

def first (ξ : ℂ) : Exponent := (-Complex.I * conj ξ / 2) • coord
def second (ξ : ℂ) : Exponent := (-Complex.I * ξ / 2) • conjugate.comp coord

theorem pair_square (ξ : ℂ) :
    (first ξ (axis 0)^2 + first ξ (axis 1)^2 = 0) ∧
    (second ξ (axis 0)^2 + second ξ (axis 1)^2 = 0) := by
  constructor
  · simp only [first, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_pow,
      ← mul_add, coord_square, mul_zero]
  · have h := congrArg (fun z : ℂ => conj z) coord_square
    simp only [map_add, map_pow, map_zero] at h
    change ((-Complex.I * ξ / 2) * conj (coord (axis 0)))^2 +
      ((-Complex.I * ξ / 2) * conj (coord (axis 1)))^2 = 0
    rw [mul_pow, mul_pow, ← mul_add, h, mul_zero]

theorem pair_norm (ξ : ℂ) (x : Point) :
    ‖first ξ x‖ ≤ ‖ξ‖*‖x‖/2 ∧ ‖second ξ x‖ ≤ ‖ξ‖*‖x‖/2 := by
  change ‖(-Complex.I * conj ξ / 2) * chart x‖ ≤ _ ∧
    ‖(-Complex.I * ξ / 2) * conj (chart x)‖ ≤ _
  simp only [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_two, Complex.norm_conj,
    one_mul, chart.norm_map]
  constructor <;> exact le_of_eq (by ring)

/-- C. The product is exactly the negative-sign angular Fourier kernel. -/
theorem plane_product (ξ : ℂ) (x : Point) :
    plane (first ξ) x * plane (second ξ) x = wave ξ (chart x) := by
  change Complex.exp ((-Complex.I * conj ξ / 2) * chart x) *
    Complex.exp ((-Complex.I * ξ / 2) * conj (chart x)) = _
  rw [← Complex.exp_add, wave, Complex.re_eq_add_conj, map_mul, starRingEnd_self_apply]
  congr 1
  ring

/-- C. Pointwise evaluation on the open disk follows from agreement
a.e. and the continuity of the Fourier synthesis on the plane. -/
theorem initial_eq {A : Exponent} {v : Coeff} (h : diskEval v = restrictDisk (datum A))
    {x : Point} (hx : x ∈ ball 1) : field v x = plane A x := by
  have he : ∀ᵐ p : Point, p ∈ ball 1 → field v p = plane A p := by
    filter_upwards [agrees_iff.mp h, datum_ae A] with p hp ht
    intro h₁
    have h₇ : p ∈ closedSeven := by
      have hm := mem_ball.mp h₁
      rw [closedSeven, Metric.mem_closedBall, dist_zero_right]
      linarith
    rw [hp h₁, ht, Set.indicator_of_mem h₇]
  by_contra hne
  let O := ball 1 ∩ {p : Point | field v p = plane A p}ᶜ
  have ho : IsOpen O := Metric.isOpen_ball.inter
    (isClosed_eq (field_cont v) (plane_cont A)).isOpen_compl
  have hp : 0 < volume O := ho.measure_pos volume ⟨x, hx, hne⟩
  exact hp.ne' (measure_mono_null (s := O) (t := {p : Point | ¬ (p ∈ ball 1 → field v p = plane A p)})
    (fun p hO hh => hO.2 (hh hO.1)) (ae_iff.mp he))

open Helmholtz.Data

def pairing (a b : Medium) (U V : ℂ → Coeff) (z : ℂ) := form a b (U z) (V z)

theorem pairing_zero (a b : Medium) (ξ : ℂ) (U V : ℂ → Coeff)
    (hu : diskEval (U 0) = restrictDisk (datum (first ξ)))
    (hv : diskEval (V 0) = restrictDisk (datum (second ξ))) :
    pairing a b U V 0 = (turn : ℂ) * mediumProfile a b ξ := by
  have he := Helmholtz.Continuation.Original.Sobolev.wave_pair a b ξ 0
  rw [add_zero] at he
  refine Eq.trans ?_ he
  change (∫ x, diskContrast a b x * realise (U 0) x * realise (V 0) x ∂diskMeasure) = _
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hp : chart.symm x ∈ ball 1 := by
    rw [mem_ball, chart.symm.norm_map]
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have h₁ := initial_eq hu hp
  have h₂ := initial_eq hv hp
  have h₃ := plane_product ξ (chart.symm x)
  simp only [field, chart.apply_symm_apply] at h₁ h₂
  rw [chart.apply_symm_apply] at h₃
  rw [mul_assoc, h₁, h₂, h₃, show wave 0 x = 1 by simp [wave], mul_one]

theorem pairing_entire (a b : Medium) {U V : ℂ → Coeff}
    (hu : Differentiable ℂ U) (hv : Differentiable ℂ V) :
    Differentiable ℂ (pairing a b U V) :=
  ((form a b).differentiable.comp hu).clm_apply hv

def scale (K T : ℝ) := 1 + dualCost * K^2 + (6+2*T)

theorem scale_pos (K : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 < scale K T := by
  have hd := dualCost_nonneg
  unfold scale
  positivity

theorem circle_arithmetic {Y K T r t p : ℝ}
    (hy : 0 ≤ Y) (ht : 0 ≤ T) (hp : p ≤ t) (ht' : 0 ≤ t) :
    dualCost * Y * (K*(1+t)^3*Real.exp (T*p)*Real.exp (7*r/2)) *
      (K*(1+t)^3*Real.exp (T*p)*Real.exp (7*r/2)) ≤
        scale K T * Real.exp (7*r + scale K T * t) * Y := by
  have hd := dualCost_nonneg
  have hc : dualCost*K^2 ≤ scale K T := by unfold scale; linarith
  have h₁ : 6+2*T ≤ scale K T := by unfold scale; linarith [mul_nonneg hd (sq_nonneg K)]
  have ha : (1+t)^6 ≤ Real.exp (6*t) := by
    have h := pow_le_pow_left₀ (show 0 ≤ 1+t by positivity)
      (show 1+t ≤ Real.exp t by simpa [add_comm] using Real.add_one_le_exp t) 6
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using h
  have he : (1+t)^6 * Real.exp (2*(T*p) + 7*r) ≤ Real.exp (7*r + scale K T*t) := by
    refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hp ht, mul_le_mul_of_nonneg_right h₁ ht'])
  calc
    _ = dualCost*K^2 * ((1+t)^6 * Real.exp (2*(T*p)+7*r)) * Y := by
      rw [show 2*(T*p)+7*r = T*p + T*p + (7*r/2+7*r/2) by ring]
      simp only [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hc he (by positivity)
      (scale_pos K ht).le) hy

/-- The trace remembers both graph components on the identical medium. -/
def Physical (n : Point → ℝ) (U : ℂ → Coeff) : Prop :=
  ∃ u y : ℂ → Space, Differentiable ℂ u ∧ Differentiable ℂ y ∧
    (∀ z, weakMap lap (u z) = weakMap plain (y z)) ∧
    (∀ z, ∀ᵐ x : Point, y z x = z^2 * (n x : ℂ) * u z x) ∧
    ∀ z, diskEval (U z) = restrictDisk (u z)

/-- C. The threshold and the constants precede every individual medium
and frequency. No harmonic-datum norm, pairing estimate, or circle
estimate is supplied as an input. The positive-frequency spatial estimate
and the free qualitative local regularity problem remain open. -/
theorem uniform_circle (reg : LocalH2) (S : Set Medium) (hne : S.Nonempty)
    {m B R T : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (hT : observationTime B R ≤ T)
    (hc : ∀ a ∈ S, Continuous a.n)
    (hl : ∀ a ∈ S, ∀ x, m ≤ a.n x) (hb : ∀ a ∈ S, ∀ x, a.n x ≤ B)
    (res : ∀ a ∈ S, ∀ k : ℝ, SpatialGraph.cutoff (spatialLength B) ≤ k →
      ∀ f : Sample, k^2 * (∫ x, ‖f.val x‖^2) ≤ R^2 * ∫ x, ‖source a.n k f x‖^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ ξ : ℂ,
      ∃ U V : ℂ → Coeff, Differentiable ℂ U ∧ Differentiable ℂ V ∧
        Physical a.n U ∧ Physical b.n V ∧ Differentiable ℂ (pairing a b U V) ∧
        pairing a b U V 0 = (turn : ℂ) * mediumProfile a b ξ ∧
        ∀ z, ‖pairing a b U V z‖ ≤ C * Real.exp (7*‖ξ‖ + C*‖z‖) *
          negativeNorm (mediumProfile a b) := by
  obtain ⟨a₀,ha₀⟩ := hne
  have hB : 0 < B := (hm.trans_le (hl a₀ ha₀ 0)).trans_le (hb a₀ ha₀ 0)
  obtain ⟨L,hL⟩ := common_lift reg
  have ht : 0 ≤ T := zero_le_one.trans (duration_spec (spatialLength B)
    (SpatialGraph.graphCost (spatialLength B) (B*R)) T hT).1
  let K := localCost L m B T * ‖oneSeven‖
  have hK : 0 ≤ K := mul_nonneg (localCost_nonneg _ _ _ _) (norm_nonneg _)
  refine ⟨scale K T, scale_pos K ht, ?_⟩
  intro a ha b hb' ξ
  have one (d : Medium) (hd : d ∈ S) (A : Exponent)
      (hA : A (axis 0)^2 + A (axis 1)^2 = 0)
      (hN : ∀ x, ‖A x‖ ≤ ‖ξ‖ * ‖x‖ / 2) :
      ∃ U : ℂ → Coeff, Differentiable ℂ U ∧ Physical d.n U ∧
        diskEval (U 0) = restrictDisk (datum A) ∧
        ∀ z, ‖U z‖ ≤ K * (1+‖z‖)^3 * Real.exp (T*|z.im|) * Real.exp (7*‖ξ‖/2) := by
    obtain ⟨U,hU,_,hg,u,y,du,dy,hu,_,hw,hmu,_,hf⟩ :=
      entire_on_disk L hL hm hR (hc d hd) (hl d hd) (hb d hd) (res d hd)
        hT (datum A) (datum_harmonic A hA)
    refine ⟨U,hU,⟨u,y,du,dy,hw,hmu,hf⟩, by rw [hf, hu], ?_⟩
    intro z
    have hnn := localCost_nonneg L m B T
    refine (hg z).trans ?_
    exact (mul_le_mul_of_nonneg_left (datum_bound A hN (norm_nonneg _))
      (show 0 ≤ localCost L m B T * (1+‖z‖)^3 * Real.exp (T*|z.im|) by positivity)).trans_eq
      (by unfold K; ring)
  obtain ⟨U,du,pu,hu,eu⟩ := one a ha (first ξ) (pair_square ξ).1 (fun x => (pair_norm ξ x).1)
  obtain ⟨V,dv,pv,hv,ev⟩ := one b hb' (second ξ) (pair_square ξ).2 (fun x => (pair_norm ξ x).2)
  refine ⟨U,V,du,dv,pu,pv,pairing_entire a b du dv,pairing_zero a b ξ U V hu hv,?_⟩
  intro z
  have hy : 0 ≤ negativeNorm (mediumProfile a b) := Real.sqrt_nonneg _
  have hd := dualCost_nonneg
  refine (dual_bound a b (U z) (V z)).trans ?_
  refine le_trans ?_ (circle_arithmetic (K := K) (r := ‖ξ‖) hy ht
    (Complex.abs_im_le_norm z) (norm_nonneg z))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (eu z) (mul_nonneg hd hy))
    (ev z) (norm_nonneg _) (by positivity)

#print axioms plane_cont
#print axioms plane_deriv
#print axioms plane_int
#print axioms transfer_dir
#print axioms transfer_twice
#print axioms closed_mem
#print axioms datum_ae
#print axioms datum_bound
#print axioms datum_harmonic
#print axioms coord_square
#print axioms pair_square
#print axioms pair_norm
#print axioms plane_product
#print axioms initial_eq
#print axioms pairing_zero
#print axioms pairing_entire
#print axioms scale_pos
#print axioms circle_arithmetic
#print axioms uniform_circle

end Helmholtz.WaveWindow.FirstWave.CommonDisk
end
