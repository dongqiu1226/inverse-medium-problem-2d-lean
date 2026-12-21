import EqualEnergyPatch
import Helmholtz.P1S4Distort
import Helmholtz.ShortSymbol

/-!
The balanced branch has uniformly positive length inside the true
equal-energy set. Only the lower Lipschitz bound needs an inverse.
It is independent of the two masses because the transverse coordinate
is preserved exactly. All lengths below use Hausdorff measure in Plane.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open MeasureTheory Set EqualEnergy
open Helmholtz.ShortSymbol
open scoped ENNReal Real

abbrev lengthMeasure : Measure Plane := Measure.hausdorffMeasure 1

def curve (a b : ℝ) (z : Plane) (t : ℝ) := momentum z (balanceRoot a b t) t

variable {a b m d r R c : ℝ} {z : Plane}

theorem chord (a b : ℝ) (z : Plane) (s t : ℝ) :
    dist (curve a b z s) (curve a b z t) ^ 2 =
      ((balanceRoot a b s-balanceRoot a b t)^2+(s-t)^2)*‖z‖^2 := by
  rw [dist_eq_norm,show curve a b z s - curve a b z t =
      momentum z (balanceRoot a b s-balanceRoot a b t) (s-t) by
    unfold curve momentum
    module]
  exact split_norm _ _ _

theorem lower_chord (a b : ℝ) (hr : r ≤ ‖z‖) (s t : ℝ) :
    r*dist s t ≤ dist (curve a b z s) (curve a b z t) := by
  refine (mul_le_mul_of_nonneg_right hr dist_nonneg).trans ?_
  apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
  rw [chord,mul_pow,Real.dist_eq,sq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

theorem upper_chord (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hne : |a-b| ≤ m/2) (hz : ‖z‖ ≤ R) (hd : d ≤ 1)
    {s t : ℝ} (hs : s ∈ Icc 0 d) (ht : t ∈ Icc 0 d) :
    dist (curve a b z s) (curve a b z t) ≤ 2*R*dist s t := by
  have hR := (norm_nonneg z).trans hz
  have he := root_lipschitz hm ha hb hne
    (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hd)
    (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hd)
  have hs' := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [div_pow,sq_abs,sq_abs] at hs'
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [chord,Real.dist_eq,mul_pow,mul_pow,sq_abs]
  refine (mul_le_mul (show (balanceRoot a b s-balanceRoot a b t)^2+(s-t)^2 ≤
    4*(s-t)^2 by nlinarith [sq_nonneg (s-t)])
    (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem length_bounds (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hne : |a-b| ≤ m/2) (hr : 0 < r) (hz : r ≤ ‖z‖) (hR : ‖z‖ ≤ R)
    (hd : 0 < d) (hu : d ≤ 1) :
    let Y := curve a b z '' Icc 0 d
    MeasurableSet Y ∧ lengthMeasure Y ≠ ∞ ∧ r*d ≤ lengthMeasure.real Y := by
  let f := curve a b z
  let X := Icc 0 d
  let Y := f '' X
  have hR' := hr.trans_le (hz.trans hR)
  have hl : LipschitzOnWith (Real.toNNReal (2*R)) f X := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [Real.coe_toNNReal _ (by positivity)]
    exact upper_chord hm ha hb hne hR hu hs ht
  have hc : IsCompact Y := isCompact_Icc.image_of_continuousOn hl.continuousOn
  have hfin : lengthMeasure Y ≠ ∞ := by
    have h := hl.hausdorffMeasure_image_le (d := 1) zero_le_one
    rw [hausdorffMeasure_real,ENNReal.rpow_one] at h
    exact ne_of_lt (lt_of_le_of_lt h (ENNReal.mul_lt_top ENNReal.coe_lt_top measure_Icc_lt_top))
  have hi : InjOn f X := by
    intro s _ t _ he
    have h := lower_chord a b hz s t
    change r*dist s t ≤ dist (f s) (f t) at h
    rw [he,dist_self] at h
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right h hr)
  have hi' : LipschitzOnWith (Real.toNNReal r⁻¹) (Function.invFunOn f X) Y := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    rw [hi.leftInvOn_invFunOn hs,hi.leftInvOn_invFunOn ht,
      Real.coe_toNNReal _ (by positivity),le_inv_mul_iff₀ hr]
    exact lower_chord a b hz s t
  have low := hi'.hausdorffMeasure_image_le (d := 1) zero_le_one
  unfold Y at low
  rw [hi.invFunOn_image (Subset.refl _),hausdorffMeasure_real,ENNReal.rpow_one] at low
  have hlow : ENNReal.ofReal r * volume X ≤ lengthMeasure Y := by
    calc
      _ ≤ ENNReal.ofReal r * (ENNReal.ofReal r⁻¹ * lengthMeasure Y) :=
        mul_le_mul_right low _
      _ = _ := by
        rw [← mul_assoc,← ENNReal.ofReal_mul hr.le,mul_inv_cancel₀ hr.ne',
          ENNReal.ofReal_one,one_mul]
  refine ⟨hc.measurableSet,hfin,?_⟩
  have h := ENNReal.toReal_mono hfin hlow
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le] at h
  simpa only [X,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hd.le,measureReal_def] using h

theorem integrate_arc (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hne : |a-b| ≤ m/2) (hr : 0 < r) (hz : r ≤ ‖z‖) (hR : ‖z‖ ≤ R)
    (hd : 0 < d) (hu : d ≤ 1) {U : Set Plane} {g : Plane → ℝ}
    (hc : 0 ≤ c) (hi : IntegrableOn g U lengthMeasure) (hp : ∀ x, 0 ≤ g x)
    (h : ∀ t ∈ Icc 0 d, curve a b z t ∈ U ∧ c ≤ g (curve a b z t)) :
    r*d*c ≤ ∫ x in U, g x ∂lengthMeasure := by
  let Y := curve a b z '' Icc 0 d
  obtain ⟨hy,hf,hl⟩ := length_bounds hm ha hb hne hr hz hR hd hu
  have sub : Y ⊆ U := by
    rintro _ ⟨t,ht,rfl⟩
    exact (h t ht).1
  refine (mul_le_mul_of_nonneg_right hl hc).trans ?_
  rw [← smul_eq_mul,← setIntegral_const]
  refine (setIntegral_mono_on (integrableOn_const hf) (hi.mono_set sub) hy ?_).trans
    (setIntegral_mono_set hi (Filter.Eventually.of_forall hp) (Filter.Eventually.of_forall sub))
  rintro _ ⟨t,ht,rfl⟩
  exact (h t ht).2

end Helmholtz.Nontrapping.ShellGain.Arc
end
