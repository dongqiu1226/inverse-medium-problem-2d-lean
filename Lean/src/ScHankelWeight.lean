import ScRadialIntegration

/-!
Lemma 4.3, lines 930–936. From the two elementary Hankel bounds
to a weighted L² estimate with the exact h^(-3/2) loss. The
order of the weight L may be arbitrarily close to 1/2.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff

open Helmholtz.Nontrapping.EscapeGraph


def spatialBracket (y : Plane) := Real.sqrt (1+‖y‖^2)
def decayWeight (L : ℝ) (y : Plane) := spatialBracket y ^ (-L)

/-- The profile includes √E in its argument and excludes
the prefactor ±i/(4 h²). E is in a compact positive interval.
At radius zero the chosen measurable representative is zero. -/
structure HankelBounds (G : ℝ → ℂ) (h A : ℝ) : Prop where
  meas : Measurable G
  at_zero : G 0 = 0
  near : ∀ r : ℝ, 0 < r → r ≤ h → ‖G r‖ ≤ A * (1+Real.log (h/r))
  far : ∀ r : ℝ, h ≤ r → ‖G r‖^2 ≤ A^2 * (h/r)

variable {h A R L : ℝ} {G : ℝ → ℂ} {x y : Plane}

theorem profile_square (hb : HankelBounds G h A) (hh : 0 < h) (ha : 0 ≤ A)
    {r : ℝ} (hr : 0 < r) :
    ‖G r‖^2 ≤ 4*A^2 * (h/r) := by
  rcases le_total r h with ht | ht
  · have hp : 0 < h/r := div_pos hh hr
    have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    rw [Real.log_sqrt hp.le] at hl
    have h₁ : 1+Real.log (h/r) ≤ 2*Real.sqrt (h/r) := by linarith
    have hm := (hb.near r hr ht).trans (mul_le_mul_of_nonneg_left h₁ ha)
    refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans_eq ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]
    ring
  · exact (hb.far _ ht).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg A]) (by positivity))

theorem bracket_one (x : Plane) : 1 ≤ spatialBracket x := by
  unfold spatialBracket
  simpa using Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖x‖) : 1 ≤ _)

theorem weight_eq (L : ℝ) (x : Plane) :
    decayWeight L x ^ 2 = spatialBracket x ^ (-(2*L)) := by
  have h := zero_le_one.trans (bracket_one x)
  rw [decayWeight,← Real.rpow_two,← Real.rpow_mul h]
  ring_nf

theorem far_weight (hl : 1/2 < L) (hx : ‖x‖ ≤ R)
    (hy : 1 ≤ dist x y) :
    decayWeight L y ^ 2 * (dist x y)⁻¹ ≤
      (R+1)^(2*L) * (dist x y)^(-(1+2*L)) := by
  have hR := (norm_nonneg _).trans hx
  have hp := zero_lt_one.trans_le hy
  have hv := zero_lt_one.trans_le (bracket_one y)
  have hb : ‖y‖ ≤ spatialBracket y := by
    simpa [spatialBracket, Real.sqrt_sq (norm_nonneg _)] using
      Real.sqrt_le_sqrt (show ‖y‖^2 ≤ 1+‖y‖^2 from le_add_of_nonneg_left zero_le_one)
  have hd : dist x y ≤ (R+1)*spatialBracket y := by
    rw [dist_eq_norm]
    nlinarith [norm_sub_le x y,bracket_one y]
  have he : (spatialBracket y)⁻¹ ≤ (R+1)/dist x y := by
    rw [le_div_iff₀ hp,inv_mul_le_iff₀ hv,mul_comm]
    exact hd
  have hm := Real.rpow_le_rpow (inv_nonneg.mpr hv.le) he (by linarith : 0 ≤ 2*L)
  rw [Real.inv_rpow hv.le,Real.div_rpow (by positivity) hp.le,div_eq_mul_inv] at hm
  rw [weight_eq,Real.rpow_neg hv.le,Real.rpow_neg hp.le,Real.rpow_add hp,
    Real.rpow_one,mul_inv]
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (dist x y)⁻¹)).trans_eq (by ring)


def radialEnvelope (x : Plane) (L : ℝ) (y : Plane) :=
  innerDisks x y + outerDisks x (1+2*L) y

theorem inner_nonnegative (x y : Plane) : 0 ≤ innerDisks x y :=
  tsum_nonneg (fun _ ↦ geometric_disk_nonneg zero_le_one (by norm_num) _ _ _)

theorem outer_nonnegative (x y : Plane) (p : ℝ) : 0 ≤ outerDisks x p y :=
  tsum_nonneg (fun _ ↦ geometric_disk_nonneg (by positivity) (by positivity) _ _ _)

theorem radial_control (hl : 1/2 < L) (hx : ‖x‖ ≤ R) (y : Plane) :
    decayWeight L y ^ 2 * (dist x y)⁻¹ ≤
      (1+(R+1)^(2*L)) * radialEnvelope x L y := by
  have hR := (norm_nonneg _).trans hx
  have h₁ : 0 ≤ radialEnvelope x L y := add_nonneg (inner_nonnegative _ _)
    (outer_nonnegative _ _ _)
  rcases le_total (dist x y) 1 with hs | hs
  · have he : decayWeight L y^2 ≤ 1 := by
      rw [weight_eq]
      exact Real.rpow_le_one_of_one_le_of_nonpos (bracket_one _) (by linarith)
    refine (mul_le_of_le_one_left (by positivity) he).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left h₁
      (le_add_of_nonneg_right (by positivity)))
    rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with hz | hp
    · rw [← hz,inv_zero]; exact h₁
    exact (inner_control x y hp hs).trans (le_add_of_nonneg_right (outer_nonnegative _ _ _))
  · refine (far_weight hl hx hs).trans ?_
    have h₂ := outer_control x y hs (by linarith : 2 < 1+2*L)
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (h₂.trans (le_add_of_nonneg_left (inner_nonnegative _ _))) (by positivity) (by positivity)

def freeHankel (h σ : ℝ) (G : ℝ → ℂ) (x y : Plane) :=
  ((σ:ℂ)*Complex.I / ((4*h^2:ℝ):ℂ)) * G (dist x y)

def hankelScale (h A R L : ℝ) := (A^2/4) * (1+(R+1)^(2*L)) * (h⁻¹)^3

theorem kernel_square (hl : 1/2 < L) (hx : ‖x‖ ≤ R)
    (hb : HankelBounds G h A) (hh : 0 < h) (ha : 0 ≤ A)
    {σ : ℝ} (hσ : |σ| = 1) (y : Plane) :
    ‖(decayWeight L y : ℂ) * freeHankel h σ G x y‖^2 ≤
      hankelScale h A R L * radialEnvelope x L y := by
  have hR := (norm_nonneg _).trans hx
  have hw := zero_lt_one.trans_le (bracket_one y)
  have hd : 0 < decayWeight L y := Real.rpow_pos_of_pos hw _
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with hz | hp
  · have hs : 0 ≤ hankelScale h A R L := by unfold hankelScale; positivity
    have he : 0 ≤ radialEnvelope x L y :=
      add_nonneg (inner_nonnegative _ _) (outer_nonnegative _ _ _)
    simpa [freeHankel,← hz,hb.at_zero] using mul_nonneg hs he
  rw [freeHankel,norm_mul,norm_mul,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    hσ,abs_of_pos hd,abs_of_pos (by positivity : 0 < 4*h^2),mul_one,
    mul_pow,mul_pow]
  have hp' := profile_square hb hh ha hp
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp' (sq_nonneg _))
    (sq_nonneg _)).trans ?_
  have hu := mul_le_mul_of_nonneg_left (radial_control hl hx y)
    (by positivity : 0 ≤ (A^2/4)*(h⁻¹)^3)
  unfold hankelScale
  convert hu using 1 <;> field_simp <;> ring


theorem weighted_hankel (hl : 1/2 < L) (hr : 0 ≤ R) (ha : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → ∀ G : ℝ → ℂ, HankelBounds G h A →
      ∀ σ : ℝ, |σ| = 1 → ∀ x : Plane, ‖x‖ ≤ R →
      ∃ w : Signal, (∀ᵐ y ∂(volume : Measure Plane),
        w y = (decayWeight L y : ℂ) * freeHankel h σ G x y) ∧
        ‖w‖ ≤ C * h ^ (-3/2:ℝ) := by
  obtain ⟨C,hC,hd⟩ := radial_integrable (by linarith : 2 < 1+2*L)
  let D := (A^2/4)*(1+(R+1)^(2*L))*C
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨Real.sqrt D+1,by positivity,?_⟩
  intro h hh G hb σ hσ x hx
  let F := fun y ↦ (decayWeight L y : ℂ) * freeHankel h σ G x y
  have hf : Measurable F := by
    have hg := hb.meas
    unfold F decayWeight spatialBracket freeHankel
    fun_prop
  have hbound := kernel_square hl hx hb hh ha hσ
  have he : Integrable (fun y ↦ ‖F y‖^2) :=
    ((hd x).1.const_mul (hankelScale h A R L)).mono_nonneg
      (show Measurable (fun y ↦ ‖F y‖^2) by fun_prop).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall hbound)
  have h₁ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr he
  let w : Signal := h₁.toLp F
  have hw : (fun y ↦ w y) =ᵐ[volume] F := h₁.coeFn_toLp
  refine ⟨w,hw,?_⟩
  have hmass : ‖w‖^2 = ∫ y, ‖F y‖^2 := by
    let u := physicalFrame.symm w
    have hu : physical u = w := physicalFrame.apply_symm_apply w
    have hu' : ‖u‖ = ‖w‖ := physicalFrame.symm.norm_map _
    rw [← hu',signal_sq_mass,hu]
    exact integral_congr_ae (hw.mono fun _ heq ↦ congrArg (fun z : ℂ ↦ ‖z‖^2) heq)
  have hscale : 0 ≤ hankelScale h A R L := by unfold hankelScale; positivity
  have hs : ‖w‖^2 ≤ (Real.sqrt D * h^(-3/2:ℝ))^2 := by
    rw [hmass]
    refine (integral_mono he ((hd x).1.const_mul (hankelScale h A R L))
      hbound).trans ?_
    rw [integral_const_mul,mul_pow,Real.sq_sqrt hD]
    refine (mul_le_mul_of_nonneg_left (hd x).2 hscale).trans_eq ?_
    have hp : (h^(-3/2:ℝ))^2 = (h⁻¹)^3 := by
      rw [← Real.rpow_two,← Real.rpow_mul hh.le,show (-3/2:ℝ)*2 = -((3:ℕ):ℝ) by norm_num,
        Real.rpow_neg hh.le,Real.rpow_natCast,inv_pow]
    rw [hp]
    unfold hankelScale D
    ring
  have hu : 0 ≤ Real.sqrt D * h^(-3/2:ℝ) := by positivity
  exact (show ‖w‖ ≤ Real.sqrt D * h^(-3/2:ℝ) by nlinarith).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

#print axioms profile_square
#print axioms bracket_one
#print axioms weight_eq
#print axioms far_weight
#print axioms inner_nonnegative
#print axioms outer_nonnegative
#print axioms radial_control
#print axioms kernel_square
#print axioms weighted_hankel

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
