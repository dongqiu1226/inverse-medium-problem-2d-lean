import SpatialGraph

/-!
Lemma 3.1, lines 573–606. Poincaré and the Green pairing on actual
compactly supported scalar tests in the two-dimensional ball of radius 7.
Only spatial test functions are differentiated here. There are no spatial
derivatives of the coefficient or of the transposed solution.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace Helmholtz.WaveWindow.FirstWave.PlanarTests

abbrev Point := EuclideanSpace ℝ (Fin 2)
abbrev Field := Point → ℂ

def axis (i : Fin 2) : Point := EuclideanSpace.single i 1
def dir (e : Point) (f : Field) (x : Point) := fderiv ℝ f x e
def d₀ := dir (axis 0)
def d₁ := dir (axis 1)
def negLap (f : Field) (x : Point) := -(d₀ (d₀ f) x + d₁ (d₁ f) x)

/-- These requirements are only for the spatial tests. They explicitly
list the directional regularity used by the two integrations. -/
def Regular (e : Point) (f : Field) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (dir e f) ∧ Continuous (dir e (dir e f)) ∧
  ∀ x, 7 ≤ ‖x‖ → f x = 0

def Test (f : Field) : Prop := Regular (axis 0) f ∧ Regular (axis 1) f

theorem axis_norm (i : Fin 2) : ‖axis i‖ = 1 := by simp [axis]

theorem dir_off (e : Point) {f : Field} (hf : ∀ y, 7 < ‖y‖ → f y = 0) {x : Point}
    (hx : 7 < ‖x‖) : dir e f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
    exact hf z hz
  unfold dir
  rw [he.fderiv_eq]
  simp

theorem dir_zero {e : Point} {f : Field} (hf : Regular e f) {x : Point}
    (hx : 7 < ‖x‖) : dir e f x = 0 :=
  dir_off e (fun y hy => hf.2.2.2 y hy.le) hx

theorem lap_zero {f : Field} (hf : Test f) {x : Point} (hx : 7 < ‖x‖) :
    negLap f x = 0 := by
  have h₀ := dir_off (axis 0) (f := d₀ f) (fun _ h => dir_zero hf.1 h) hx
  have h₁ := dir_off (axis 1) (f := d₁ f) (fun _ h => dir_zero hf.2 h) hx
  change -(dir (axis 0) (d₀ f) x + dir (axis 1) (d₁ f) x) = 0
  rw [h₀, h₁, add_zero, neg_zero]

theorem line_deriv {f : Field} (hf : Differentiable ℝ f) (x e : Point) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (dir e f (x + t • e)) t := by
  have hd : HasDerivAt (fun s : ℝ => x + s • e) e t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add x
  exact (hf _).hasFDerivAt.comp_hasDerivAt t hd

section Translate
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

theorem disk_integrable {f : Point → Z} (hc : Continuous f)
    (hs : ∀ x, 7 < ‖x‖ → f x = 0) : Integrable f := by
  let B := Metric.closedBall (0 : Point) 7
  have he : B.indicator f = f := by
    funext x
    by_cases h : x ∈ B
    · exact Set.indicator_of_mem h f
    · have h' : 7 < ‖x‖ := by
        simpa only [B, Metric.mem_closedBall, dist_zero_right, not_le] using h
      rw [Set.indicator_of_notMem h, hs x h']
  have hi : Integrable (B.indicator f) := (integrable_indicator_iff
    measurableSet_closedBall).mpr (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  exact he ▸ hi

/-- C. Fubini is justified by a constant norm integral on every
translation slice. The measure of the time segment is finite. -/
theorem translates {f : Point → Z} (hc : Continuous f) (hi : Integrable f)
    (e : Point) (a : ℝ) :
    Integrable (fun p : ℝ × Point => f (p.2 + p.1 • e))
      ((volume.restrict (Ioc (0:ℝ) a)).prod volume) := by
  have ht : Continuous (fun p : ℝ × Point => f (p.2 + p.1 • e)) := by fun_prop
  refine (integrable_prod_iff ht.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards with t
    exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving
      (measurePreserving_add_right (volume : Measure Point) (t • e)))
  · have he (t : ℝ) : (∫ x : Point, ‖f (x + t • e)‖) = ∫ x, ‖f x‖ :=
      integral_add_right_eq_self (fun x => ‖f x‖) (t • e)
    change Integrable (fun t : ℝ => ∫ x : Point, ‖f (x + t • e)‖)
      (volume.restrict (Ioc (0:ℝ) a))
    simp_rw [he]
    have h : IntervalIntegrable (fun _ : ℝ => ∫ x, ‖f x‖) volume 0 a := intervalIntegrable_const
    exact h.1

theorem average {f : Point → Z} (hc : Continuous f) (hi : Integrable f)
    (e : Point) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x : Point, ∫ t in (0:ℝ)..a, f (x + t • e)) = a • (∫ x, f x) := by
  calc
    _ = ∫ t in (0:ℝ)..a, ∫ x : Point, f (x + t • e) := by
      simp_rw [intervalIntegral.integral_of_le ha]
      exact (integral_integral_swap (f := fun t x => f (x + t • e)) (translates hc hi e a)).symm
    _ = ∫ _t : ℝ in (0:ℝ)..a, ∫ x, f x := by
      apply intervalIntegral.integral_congr
      intro t _
      exact integral_add_right_eq_self f (t • e)
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero]

theorem average_integrable {f : Point → ℝ} (hc : Continuous f) (hi : Integrable f)
    (hn : ∀ x, 0 ≤ f x) (e : Point) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x : Point => ∫ t in (0:ℝ)..a, f (x + t • e)) := by
  have h : Integrable (fun p : Point × ℝ => f (p.1 + p.2 • e))
      (volume.prod (volume.restrict (Ioc (0:ℝ) a))) := (translates hc hi e a).swap
  have hb := ((integrable_prod_iff h.aestronglyMeasurable).mp h).2
  simp_rw [intervalIntegral.integral_of_le ha]
  change Integrable (fun x : Point => ∫ t in Ioc (0:ℝ) a, ‖f (x + t • e)‖) at hb
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _)] using hb

/-- C. Integrate the derivative on a segment of length one and then
translate in the full plane. There is no boundary integral at infinity. -/
theorem integral_direction_zero {f g : Point → Z} (e : Point)
    (hi : Integrable f) (hc : Continuous g) (hg : Integrable g)
    (hd : ∀ x : Point, ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (x+s • e))
      (g (x+t • e)) t) : (∫ x, g x) = 0 := by
  have hline (x : Point) : (∫ t in (0:ℝ)..1, g (x+t • e)) = f (x+e) - f x := by
    have hcont : Continuous (fun t : ℝ => g (x+t • e)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd x t)
      (hcont.intervalIntegrable _ _)]
    simp
  have ht := average hc hg e (show (0:ℝ) ≤ 1 by norm_num)
  simp_rw [hline] at ht
  have hshift : Integrable (fun x => f (x+e)) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving
      (measurePreserving_add_right (volume : Measure Point) e))
  rw [integral_sub hshift hi, integral_add_right_eq_self f e, sub_self, one_smul] at ht
  exact ht.symm
end Translate

/-- C. A one-dimensional square-mean estimate at the diameter of B₇.
The sign of the time derivative is irrelevant. -/
theorem diameter_square {g : ℝ → ℝ} (hc : Continuous g) {D : ℝ} (hd : 0 ≤ D)
    (h : D ≤ ∫ t in (0:ℝ)..14, g t) :
    D^2 ≤ 14 * (∫ t in (0:ℝ)..14, g t ^ 2) := by
  have hi := hc.intervalIntegrable (μ := volume) (0:ℝ) 14
  have hsq : IntervalIntegrable (fun t => g t^2) volume (0:ℝ) 14 :=
    (hc.pow 2).intervalIntegrable _ _
  have h₁ : (∫ t in (0:ℝ)..14, 2*14*D*g t) ≤ ∫ t in (0:ℝ)..14,
      14^2 * g t^2 + D^2 := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hi.const_mul _)
      ((hsq.const_mul _).add intervalIntegrable_const) ?_
    intro t _
    nlinarith only [sq_nonneg (14 * g t - D)]
  rw [intervalIntegral.integral_add (hsq.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h₁
  nlinarith only [h₁, mul_le_mul_of_nonneg_left h hd]

theorem line_square {e : Point} (he : ‖e‖ = 1) {f : Field}
    (hf : Regular e f) (x : Point) :
    ‖f x‖ ^ 2 ≤ 14 * (∫ t in (0:ℝ)..14, ‖dir e f (x+t • e)‖ ^ 2) := by
  have hc : Continuous (fun t : ℝ => dir e f (x+t • e)) :=
    hf.2.1.continuous.comp (by fun_prop : Continuous (fun t : ℝ => x+t • e))
  refine diameter_square hc.norm (norm_nonneg _) ?_
  by_cases hx : 7 ≤ ‖x‖
  · rw [hf.2.2.2 x hx, norm_zero]
    exact intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun t => norm_nonneg _)
  have ho : 7 ≤ ‖x + (14:ℝ) • e‖ := by
    have h := norm_sub_le (x + (14:ℝ) • e) x
    rw [add_sub_cancel_left, norm_smul, he, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h
    linarith
  have hft : (∫ t in (0:ℝ)..14, dir e f (x+t • e)) = -f x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => line_deriv hf.1 x e t) (hc.intervalIntegrable _ _)]
    simp [hf.2.2.2 _ ho]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 14)] at hft ⊢
  have h := norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0:ℝ) 14))
    (fun t => dir e f (x+t • e))
  rw [hft, norm_neg] at h
  exact h

theorem dir_square_integrable {e : Point} {f : Field} (hf : Regular e f) :
    Integrable (fun x => ‖dir e f x‖ ^ 2) := by
  apply disk_integrable (hf.2.1.continuous.norm.pow 2)
  intro x hx
  simp [dir_zero hf hx]

/-- C. A uniform Poincaré bound with only the upper weight bound B.
The ball, measure, and spatial derivative are concrete. -/
theorem weighted_square {n : Point → ℝ} {B : ℝ} (hc : Continuous n)
    (hn : ∀ x, 0 ≤ n x ∧ n x ≤ B) {f : Field} (hf : Test f) :
    (∫ x, n x * ‖f x‖^2) ≤ B * 14^2 * ∫ x, ‖d₀ f x‖^2 := by
  have hb := (hn 0).1.trans (hn 0).2
  let g := fun x => ‖d₀ f x‖ ^ 2
  have hg : Continuous g := hf.1.2.1.continuous.norm.pow 2
  have hi : Integrable g := dir_square_integrable hf.1
  have hM := average_integrable hg hi (fun x => sq_nonneg _) (axis 0)
    (show (0:ℝ) ≤ 14 by norm_num)
  have hN : Integrable (fun x => n x * ‖f x‖^2) := by
    apply disk_integrable (hc.mul (hf.1.1.continuous.norm.pow 2))
    intro x hx
    simp [hf.1.2.2.2 x hx.le]
  calc
    _ ≤ ∫ x : Point, (B*14) * (∫ t in (0:ℝ)..14, g (x+t • axis 0)) := by
      refine integral_mono hN (hM.const_mul (B*14)) ?_
      intro x
      refine (mul_le_mul_of_nonneg_right (hn x).2 (sq_nonneg ‖f x‖)).trans ?_
      dsimp only
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (line_square (axis_norm 0) hf.1 x) hb
    _ = _ := by
      rw [integral_const_mul, average hg hi (axis 0) (by norm_num : (0:ℝ) ≤ 14), smul_eq_mul]
      unfold g
      ring

def conjugate : ℂ →L[ℝ] ℂ where
  toFun := conj
  map_add' := map_add _
  map_smul' := by
    intro c z
    simp [Complex.real_smul]
  cont := by fun_prop

theorem pairing_integrable {a b : Field} (ha : Continuous a) (hb : Continuous b)
    (hs : ∀ x, 7 < ‖x‖ → b x = 0) :
    Integrable (fun x => conj (a x) * b x) := by
  apply disk_integrable ((conjugate.continuous.comp ha).mul hb)
  intro x hx
  change conj (a x) * b x = 0
  rw [hs x hx, mul_zero]

/-- C. A coordinate Green identity, obtained from differentiation along
lines, not from an assumed integration by parts formula for the equation. -/
theorem green_dir {e : Point} {u v : Field} (hu : Regular e u) (hv : Regular e v) :
    (∫ x, conj (dir e (dir e u) x) * v x) +
      (∫ x, conj (dir e u x) * dir e v x) = 0 := by
  have hvs : ∀ x, 7 < ‖x‖ → v x = 0 := fun x hx => hv.2.2.2 x hx.le
  have hi := pairing_integrable hu.2.1.continuous hv.1.continuous hvs
  have h₁ := pairing_integrable hu.2.2.1 hv.1.continuous hvs
  have h₂ := pairing_integrable hu.2.1.continuous hv.2.1.continuous (fun _ h => dir_zero hv h)
  rw [← integral_add h₁ h₂]
  refine integral_direction_zero e hi ?_ (h₁.add h₂) ?_
  · exact ((conjugate.continuous.comp hu.2.2.1).mul hv.1.continuous).add
      ((conjugate.continuous.comp hu.2.1.continuous).mul hv.2.1.continuous)
  · intro x t
    have h : HasDerivAt (fun s : ℝ => conj (dir e u (x+s • e)))
        (conj (dir e (dir e u) (x+t • e))) t :=
      conjugate.hasFDerivAt.comp_hasDerivAt t (line_deriv hu.2.1 x e t)
    exact h.mul (line_deriv hv.1 x e t)

/-- C. The two Cartesian components give the full gradient pairing.
The sign corresponds to the positive operator -Δ. -/
theorem green_plane {u v : Field} (hu : Test u) (hv : Test v) :
    (∫ x, conj (negLap u x) * v x) =
      (∫ x, conj (d₀ u x) * d₀ v x) + (∫ x, conj (d₁ u x) * d₁ v x) := by
  have hs : ∀ x, 7 < ‖x‖ → v x = 0 := fun x hx => hv.1.2.2.2 x hx.le
  have h₀ := pairing_integrable hu.1.2.2.1 hv.1.1.continuous hs
  have h₁ := pairing_integrable hu.2.2.2.1 hv.1.1.continuous hs
  have h := green_dir hu.1 hv.1
  have k := green_dir hu.2 hv.2
  simp only [negLap, d₀, d₁, map_neg, map_add, neg_mul, add_mul]
  rw [integral_neg, integral_add h₀ h₁]
  linear_combination -h - k

#print axioms axis_norm
#print axioms dir_off
#print axioms dir_zero
#print axioms lap_zero
#print axioms line_deriv
#print axioms disk_integrable
#print axioms translates
#print axioms average
#print axioms average_integrable
#print axioms integral_direction_zero
#print axioms diameter_square
#print axioms line_square
#print axioms dir_square_integrable
#print axioms weighted_square
#print axioms pairing_integrable
#print axioms green_dir
#print axioms green_plane

end Helmholtz.WaveWindow.FirstWave.PlanarTests
end
