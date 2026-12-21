import Helmholtz.Simple
import Helmholtz.SimpleInterpolation

/-!
# Tangential derivatives and boundary rigidity

Lines 1560–1620. The two optical length comparisons are still geometric inputs.
This file proves the integration by parts and the endpoint swap for the actual
period square. It also proves the order-five interpolation inequality on that
square, including the case of zero travel-time difference.
-/

noncomputable section
open MeasureTheory
namespace Helmholtz.Simple

def periodSq (L : ℝ) (f : ℝ → ℝ → ℝ) : ℝ := box L (fun s t => f s t ^ 2)

theorem periodSq_nonneg {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ → ℝ) :
    0 ≤ periodSq L f :=
  intervalIntegral.integral_nonneg_of_forall hL fun _ =>
    intervalIntegral.integral_nonneg_of_forall hL fun _ => sq_nonneg _

theorem box_swap (L : ℝ) {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    box L f = box L (fun s t => f t s) := by
  have hi : IntegrableOn (Function.uncurry f)
      (Set.uIcc (0 : ℝ) L ×ˢ Set.uIcc (0 : ℝ) L) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact intervalIntegral_intervalIntegral_swap (F := f)
    (hi.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

theorem box_parts (L : ℝ) {f g u v : ℝ → ℝ → ℝ}
    (hu : Continuous (Function.uncurry u)) (hv : Continuous (Function.uncurry v))
    (hf : ∀ s t, HasDerivAt (f s) (u s t) t)
    (hg : ∀ s t, HasDerivAt (g s) (v s t) t)
    (hp : ∀ s, f s L * g s L = f s 0 * g s 0) :
    box L (fun s t => f s t * v s t) = - box L (fun s t => u s t * g s t) := by
  unfold box
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun s _ =>
    periodic_parts (hf s) (hg s) (hu.uncurry_left s) (hv.uncurry_left s) (hp s)

/-- The mixed derivative is the difference of the two incoming densities.
The boundary product is periodic even if neither travel time is smooth at
the diagonal. Only their difference is differentiated. -/
theorem rigidity_pairing {L : ℝ} (hL : 0 ≤ L) {w d p q : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w)) (hd : Continuous (Function.uncurry d))
    (hp : Continuous (Function.uncurry p)) (hq : Continuous (Function.uncurry q))
    (hder : ∀ s t, HasDerivAt (w s) (d s t) t)
    (hmix : ∀ s t, HasDerivAt (fun x => d x s) (p s t - q s t) t)
    (hper : ∀ s, w s L * d L s = w s 0 * d 0 s) :
    box L (fun s t => w s t * p s t) + box L (fun s t => -w s t * q s t) ≤
      periodSq L d := by
  have hsw : Continuous (Function.uncurry fun s t => d t s) := hd.comp continuous_swap
  have hcross : Continuous (Function.uncurry fun s t => d s t * d t s) := hd.mul hsw
  have hsum : box L (fun s t => w s t * p s t) + box L (fun s t => -w s t * q s t) =
      box L (fun s t => w s t * (p s t - q s t)) := by
    rw [← box_add L (F := fun s t => w s t * p s t) (G := fun s t => -w s t * q s t)
      (hw.mul hp) (hw.neg.mul hq)]
    congr 1
    funext s t
    ring
  have hparts := box_parts L (f := w) (g := fun s t => d t s)
    (u := d) (v := fun s t => p s t - q s t) hd (hp.sub hq) hder hmix hper
  rw [hsum, hparts]
  have hbound : box L (fun s t => (-2) * (d s t * d t s)) ≤
      box L (fun s t => d s t ^ 2 + d t s ^ 2) := by
    refine box_mono hL (continuous_const.mul hcross) ((hd.pow 2).add (hsw.pow 2)) ?_
    intro s _ t _
    nlinarith only [sq_nonneg (d s t + d t s)]
  rw [box_scale, box_add L (F := fun s t => d s t ^ 2) (G := fun s t => d t s ^ 2)
      (by exact hd.pow 2) (by exact hsw.pow 2),
      ← box_swap L (f := fun s t => d s t ^ 2) (by exact hd.pow 2)] at hbound
  unfold periodSq
  linarith only [hbound]

/-- Lemma 5.3 after the two Santaló comparisons. The derivative
d is taken in the second slot. The final integral uses the first slot,
identified from the symmetry of the travel time. -/
theorem rigidity_from_lengths
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m₁ m₂ : E)
    {L : ℝ} (hL : 0 ≤ L) {w d p q : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w)) (hd : Continuous (Function.uncurry d))
    (hp : Continuous (Function.uncurry p)) (hq : Continuous (Function.uncurry q))
    (hsym : ∀ s t, w s t = w t s)
    (hder : ∀ s t, HasDerivAt (w s) (d s t) t)
    (hmix : ∀ s t, HasDerivAt (fun x => d x s) (p s t - q s t) t)
    (hper : ∀ s, w s L * d L s = w s 0 * d 0 s)
    (h₁ : 2 * Real.pi * inner ℝ m₁ (m₁ - m₂) ≤ box L (fun s t => w s t * p s t))
    (h₂ : 2 * Real.pi * inner ℝ m₂ (m₂ - m₁) ≤ box L (fun s t => -w s t * q s t)) :
    2 * Real.pi * ‖m₁ - m₂‖ ^ 2 ≤
      periodSq L (fun s t => deriv (fun x => w x t) s) := by
  have he : (fun s t => deriv (fun x => w x t) s) = (fun s t => d t s) := by
    funext s t
    rw [show (fun x => w x t) = w t from funext fun x => hsym x t]
    exact (hder t s).deriv
  rw [he]
  change _ ≤ box L (fun s t => d t s ^ 2)
  rw [← box_swap L (f := fun s t => d s t ^ 2) (by exact hd.pow 2)]
  refine le_trans ?_ (rigidity_pairing hL hw hd hp hq hder hmix hper)
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← real_inner_self_eq_norm_sq, inner_sub_left,
    show m₂ - m₁ = -(m₁ - m₂) by abel, inner_neg_right]
  exact le_of_eq (by ring)

/-- On a periodic square, adjacent derivative energies are log convex. -/
theorem periodSq_logconvex {L : ℝ} (hL : 0 ≤ L) {f g j : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hj : Continuous (Function.uncurry j))
    (hder : ∀ s t, HasDerivAt (f s) (g s t) t)
    (hder' : ∀ s t, HasDerivAt (g s) (j s t) t)
    (hper : ∀ s, f s L * g s L = f s 0 * g s 0) :
    periodSq L g ^ 2 ≤ periodSq L f * periodSq L j := by
  have hparts := box_parts L hg hj hder hder' hper
  simp only [← sq] at hparts
  apply Interpolation.energy_logconvex
  intro x y
  have h := periodSq_nonneg hL (fun s t => x * f s t + y * j s t)
  unfold periodSq at h ⊢
  have he : (fun s t => (x * f s t + y * j s t) ^ 2) =
      (fun s t => x ^ 2 * f s t ^ 2 + (2 * x * y) * (f s t * j s t) + y ^ 2 * j s t ^ 2) := by
    funext s t
    ring
  have hc₁ : Continuous (Function.uncurry fun s t => x ^ 2 * f s t ^ 2) :=
    continuous_const.mul (hf.pow 2)
  have hc₂ : Continuous (Function.uncurry fun s t => (2 * x * y) * (f s t * j s t)) :=
    continuous_const.mul (hf.mul hj)
  rw [he, box_add L (F := fun s t => x ^ 2 * f s t ^ 2 + (2 * x * y) * (f s t * j s t))
    (G := fun s t => y ^ 2 * j s t ^ 2) (by exact hc₁.add hc₂) (by exact continuous_const.mul (hj.pow 2)),
    box_add L hc₁ hc₂, box_scale, box_scale, box_scale, hparts] at h
  linarith only [h]


/-- The entries are derivatives in the second coordinate up to order five.
The value d 0 is the travel-time difference. -/
structure PeriodicJet (L : ℝ) (d : ℕ → ℝ → ℝ → ℝ) : Prop where
  cont : ∀ j ≤ 5, Continuous (Function.uncurry (d j))
  diff : ∀ j < 5, ∀ s t, HasDerivAt (d j s) (d (j + 1) s t) t
  seam : ∀ j < 5, ∀ s, d j s L = d j s 0

theorem periodSq_five {L : ℝ} (hL : 0 ≤ L) {d : ℕ → ℝ → ℝ → ℝ}
    (h : PeriodicJet L d) :
    periodSq L (d 1) ^ 5 ≤ periodSq L (d 0) ^ 4 * periodSq L (d 5) := by
  have step (i : ℕ) (hi : i ≤ 3) :
      periodSq L (d (i + 1)) ^ 2 ≤ periodSq L (d i) * periodSq L (d (i + 2)) :=
    periodSq_logconvex hL (h.cont i (by omega)) (h.cont (i+1) (by omega))
      (h.cont (i+2) (by omega)) (h.diff i (by omega)) (h.diff (i+1) (by omega))
      (fun s => by rw [h.seam i (by omega), h.seam (i+1) (by omega)])
  exact Interpolation.order_five
    (periodSq_nonneg hL (d 0)) (periodSq_nonneg hL (d 1))
    (periodSq_nonneg hL (d 2)) (periodSq_nonneg hL (d 3))
    (periodSq_nonneg hL (d 4)) (periodSq_nonneg hL (d 5))
    (step 0 (by decide)) (step 1 (by decide)) (step 2 (by decide)) (step 3 (by decide))

theorem interpolate_fifth_power {Y M Z : ℝ} (hY : 0 ≤ Y) (hM : 0 ≤ M) (hd : 0 ≤ Z)
    (h : Z ^ 5 ≤ (Y ^ 2) ^ 4 * M ^ 2) :
    Real.sqrt Z ≤ M ^ ((1 : ℝ) / 5) * Y ^ ((4 : ℝ) / 5) := by
  have h₁ : (Real.sqrt (Z) ^ 5) ^ 2 ≤ (M * Y ^ 4) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm 5 2, pow_mul, Real.sq_sqrt hd]
    exact h.trans_eq (by ring)
  have h₂ := (sq_le_sq₀ (by positivity) (by positivity)).mp h₁
  have h₃ := Real.rpow_le_rpow (by positivity) h₂ (by norm_num : (0 : ℝ) ≤ 1 / 5)
  rw [← Real.rpow_natCast_mul (Real.sqrt_nonneg _), Real.mul_rpow hM (by positivity),
    ← Real.rpow_natCast_mul hY] at h₃
  norm_num at h₃ ⊢
  exact h₃

theorem tangential_interpolation {L Y M : ℝ} (hL : 0 ≤ L) {d : ℕ → ℝ → ℝ → ℝ}
    (h : PeriodicJet L d) (hY : 0 ≤ Y) (hM : 0 ≤ M)
    (hy : periodSq L (d 0) = Y ^ 2) (hm : periodSq L (d 5) ≤ M ^ 2) :
    Real.sqrt (periodSq L (d 1)) ≤ M ^ ((1 : ℝ) / 5) * Y ^ ((4 : ℝ) / 5) := by
  have he := periodSq_five hL h
  rw [hy] at he
  exact interpolate_fifth_power hY hM (periodSq_nonneg hL _)
    (he.trans (mul_le_mul_of_nonneg_left hm (by positivity)))

/-- The second conclusion of (prelim). Neither an interpolation constant
nor a boundary rigidity inequality is assumed. The remaining geometric
hypotheses are the length comparisons, mixed derivative and regularity. -/
theorem medium_bound_from_lengths
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m₁ m₂ : E)
    {L X Y A M : ℝ} (hL : 0 ≤ L) {d : ℕ → ℝ → ℝ → ℝ} {p q : ℝ → ℝ → ℝ}
    (hj : PeriodicJet L d) (hp : Continuous (Function.uncurry p))
    (hq : Continuous (Function.uncurry q))
    (hmix : ∀ s t, HasDerivAt (fun x => d 1 x s) (p s t - q s t) t)
    (hper : ∀ s, d 1 L s = d 1 0 s)
    (h₁ : 2 * Real.pi * inner ℝ m₁ (m₁ - m₂) ≤ box L (fun s t => d 0 s t * p s t))
    (h₂ : 2 * Real.pi * inner ℝ m₂ (m₂ - m₁) ≤ box L (fun s t => -d 0 s t * q s t))
    (hY : 0 ≤ Y) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hy : periodSq L (d 0) = Y ^ 2) (hm : periodSq L (d 5) ≤ M ^ 2)
    (hX : X ≤ A * ‖m₁ - m₂‖) :
    X ≤ A * M ^ ((1 : ℝ) / 5) * Y ^ ((4 : ℝ) / 5) := by
  have hpairs := rigidity_pairing hL (hj.cont 0 (by decide)) (hj.cont 1 (by decide))
    hp hq (hj.diff 0 (by decide)) hmix (fun s => by rw [hj.seam 0 (by decide), hper])
  refine phase_to_medium hY (Real.sqrt_nonneg _) hA hX (norm_nonneg _) ?_
    (tangential_interpolation hL hj hY hM hy hm)
  rw [Real.sq_sqrt (periodSq_nonneg hL _)]
  refine le_trans ?_ ((add_le_add h₁ h₂).trans hpairs)
  rw [← real_inner_self_eq_norm_sq, inner_sub_left,
    show m₂ - m₁ = -(m₁ - m₂) by abel, inner_neg_right]
  exact le_of_eq (by ring)


/-! ## Endpoint m = 5 with only four continuous derivatives

Here the last comparison is made on each slice. The fourth derivative
is Lipschitz; no continuous fifth derivative is required. -/

open scoped NNReal

theorem lipschitz_slice {L : ℝ} (hL : 0 ≤ L) {M : ℝ≥0} {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : LipschitzWith M g)
    (hp : f L * g L = f 0 * g 0) (x y : ℝ) :
    0 ≤ x ^ 2 * (∫ t in (0 : ℝ)..L, f t ^ 2) +
      (-2 * x * y) * (∫ t in (0 : ℝ)..L, g t ^ 2) + y ^ 2 * L * (M : ℝ) ^ 2 := by
  have hd : deriv f = g := funext fun t => (hf t).deriv
  have hc : ContDiff ℝ 1 f :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hf t).differentiableAt, hd.symm ▸ hg.continuous⟩
  have hfa : AbsolutelyContinuousOnInterval f 0 L := hc.contDiffOn.absolutelyContinuousOnInterval
  have hga : AbsolutelyContinuousOnInterval g 0 L := hg.lipschitzOnWith.absolutelyContinuousOnInterval
  have hparts := hfa.integral_mul_deriv_eq_deriv_mul hga
  rw [hp, sub_self, zero_sub, hd] at hparts
  simp only [← sq] at hparts
  have i₁ : IntervalIntegrable (fun t => x ^ 2 * f t ^ 2) volume 0 L :=
    ((hc.continuous.pow 2).intervalIntegrable _ _).const_mul _
  have i₂ : IntervalIntegrable (fun t => 2 * x * y * (f t * deriv g t)) volume 0 L :=
    (hga.intervalIntegrable_deriv.continuousOn_mul hc.continuous.continuousOn).const_mul _
  have h : 0 ≤ ∫ t in (0 : ℝ)..L,
      x ^ 2 * f t ^ 2 + 2 * x * y * (f t * deriv g t) + y ^ 2 * (M : ℝ) ^ 2 := by
    apply intervalIntegral.integral_nonneg_of_forall hL
    intro t
    have hbound : ‖deriv g t‖ ≤ (M : ℝ) := norm_deriv_le_of_lipschitz hg
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    rw [Real.norm_eq_abs, sq_abs] at hsq
    linarith only [sq_nonneg (x * f t + y * deriv g t),
      mul_le_mul_of_nonneg_left hsq (sq_nonneg y)]
  rw [intervalIntegral.integral_add (i₁.add i₂) intervalIntegrable_const,
    intervalIntegral.integral_add i₁ i₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hparts, intervalIntegral.integral_const,
    smul_eq_mul] at h
  linarith only [h]

theorem periodSq_lipschitz {L : ℝ} (hL : 0 ≤ L) {M : ℝ≥0} {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hder : ∀ s t, HasDerivAt (f s) (g s t) t)
    (hlip : ∀ s, LipschitzWith M (g s))
    (hper : ∀ s, f s L * g s L = f s 0 * g s 0) :
    periodSq L g ^ 2 ≤ periodSq L f * (L * (M : ℝ)) ^ 2 := by
  apply Interpolation.energy_logconvex
  intro x y
  have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) hL
    (fun s => lipschitz_slice hL (hder s) (hlip s) (hper s) x y)
  have cf := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun s t => f s t ^ 2) (by exact hf.pow 2) 0 L
  have cg := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun s t => g s t ^ 2) (by exact hg.pow 2) 0 L
  have i₁ := (cf.intervalIntegrable (μ := volume) 0 L).const_mul (x ^ 2)
  have i₂ := (cg.intervalIntegrable (μ := volume) 0 L).const_mul (-2 * x * y)
  rw [intervalIntegral.integral_add (i₁.add i₂) intervalIntegrable_const,
    intervalIntegral.integral_add i₁ i₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  unfold periodSq box
  linarith only [h]

/-- The order-five tangential estimate at the C⁴,¹ endpoint, with the
period included in the constant. -/
theorem tangential_endpoint {L Y : ℝ} {M : ℝ≥0} (hL : 0 ≤ L)
    {d : ℕ → ℝ → ℝ → ℝ} (hc : ∀ j ≤ 4, Continuous (Function.uncurry (d j)))
    (hd : ∀ j < 4, ∀ s t, HasDerivAt (d j s) (d (j + 1) s t) t)
    (hp : ∀ j ≤ 4, ∀ s, d j s L = d j s 0) (hlip : ∀ s, LipschitzWith M (d 4 s))
    (hY : 0 ≤ Y) (hy : periodSq L (d 0) = Y ^ 2) :
    Real.sqrt (periodSq L (d 1)) ≤ (L * (M : ℝ)) ^ ((1 : ℝ) / 5) * Y ^ ((4 : ℝ) / 5) := by
  have step (i : ℕ) (hi : i ≤ 2) :
      periodSq L (d (i + 1)) ^ 2 ≤ periodSq L (d i) * periodSq L (d (i + 2)) :=
    periodSq_logconvex hL (hc i (by omega)) (hc (i+1) (by omega))
      (hc (i+2) (by omega)) (hd i (by omega)) (hd (i+1) (by omega))
      (fun s => by rw [hp i (by omega), hp (i+1) (by omega)])
  have last := periodSq_lipschitz hL (hc 3 (by decide)) (hc 4 (by decide)) (hd 3 (by decide))
    hlip (fun s => by rw [hp 3 (by decide), hp 4 (by decide)])
  have h := Interpolation.order_five
    (periodSq_nonneg hL (d 0)) (periodSq_nonneg hL (d 1))
    (periodSq_nonneg hL (d 2)) (periodSq_nonneg hL (d 3))
    (periodSq_nonneg hL (d 4)) (sq_nonneg (L * (M : ℝ)))
    (step 0 (by decide)) (step 1 (by decide)) (step 2 (by decide)) last
  rw [hy] at h
  exact interpolate_fifth_power hY (by positivity) (periodSq_nonneg hL _) h

#print axioms lipschitz_slice
#print axioms periodSq_lipschitz
#print axioms tangential_endpoint
#print axioms periodSq_nonneg
#print axioms box_swap
#print axioms box_parts
#print axioms rigidity_pairing
#print axioms rigidity_from_lengths
#print axioms periodSq_logconvex
#print axioms periodSq_five
#print axioms interpolate_fifth_power
#print axioms tangential_interpolation
#print axioms medium_bound_from_lengths
end Helmholtz.Simple
end
