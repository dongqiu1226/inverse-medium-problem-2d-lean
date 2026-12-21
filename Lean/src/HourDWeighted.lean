import HourDPhysicalWindow
import CoPacketBound

/-!
§4.3. The exterior weight estimate for the *same* Hankel profile as
the physical resolvent. Nicholson gives the inverse-square-root
majorant even in the region r<h. This is integrable after squaring
in dimension two. The diagonal is a null set, so H 0 0 is unrestricted.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Radial (Profile zero_decay zero_measurable)
open Helmholtz.Direct.Comparison (freeField freeKernel)
open Helmholtz.Paper.Window (radialH)
open Helmholtz.WaveWindow.FirstWave.PlanarTests (space_mass)
open Helmholtz.HourD (ClassicalFacts)

variable {H : Profile} {h E a b R L : ℝ}

def outRadial (H : Profile) (h E : ℝ) := freeHankel h 1 (radialH (H 0) E h)

theorem out_measurable (c : ClassicalFacts H) (hh : 0 < h) (E : ℝ) (x : Plane) :
    Measurable (outRadial H h E x) := by
  have hm := (zero_measurable c.relations).comp
    (show Measurable (fun y => Real.sqrt E*dist x y/h) by fun_prop)
  have hpos (y : Plane) : |Real.sqrt E*dist x y/h| = Real.sqrt E*dist x y/h :=
    abs_of_nonneg (by positivity)
  simp only [Function.comp_def,hpos] at hm
  exact measurable_const.mul hm

theorem out_prefactor (hh : 0 < h) (hE : 0 ≤ E) (x y : Plane) :
    (E:ℂ) * outRadial H h E x y = ((Real.sqrt E/h:ℝ):ℂ)^2 *
      freeKernel H (Real.sqrt E/h) x y := by
  rw [outRadial,freeHankel,radialH,freeKernel,dist_comm,dist_eq_norm,
    div_mul_eq_mul_div]
  have hp : (Real.sqrt E:ℂ)^2 = (E:ℂ) := by exact_mod_cast Real.sq_sqrt hE
  have hz := Complex.ofReal_ne_zero.mpr hh.ne'
  push_cast
  rw [div_pow,hp]
  field_simp

theorem out_field (hh : 0 < h) (hE : 0 ≤ E) (g : Plane → ℂ) (x : Plane) :
    ((Real.sqrt E/h:ℝ):ℂ)^2 * freeField H (Real.sqrt E/h) g x =
      (E:ℂ)*freeAction h 1 (radialH (H 0) E h) g x := by
  rw [freeField,freeAction,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_assoc,← mul_assoc,← out_prefactor hh hE]
  rfl

theorem out_point (c : ClassicalFacts H) (hh : 0 < h) (ha : 0 < a)
    (he : a ≤ Real.sqrt E) {x y : Plane} (hy : y ≠ x) :
    ‖outRadial H h E x y‖^2 ≤ (4*a)⁻¹*(h⁻¹)^3*(dist x y)⁻¹ := by
  have hr := dist_pos.mpr (Ne.symm hy)
  have hp := ha.trans_le he
  have hq := div_pos (mul_pos hp hr) hh
  have hd := pow_le_pow_left₀ (norm_nonneg _) (zero_decay c.nicholson hq) 2
  rw [div_pow,Real.sq_sqrt hq.le] at hd
  rw [outRadial,freeHankel,radialH,norm_mul,mul_pow,norm_div,norm_mul,Complex.ofReal_one,
    norm_one,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans ?_
  field_simp
  nlinarith

theorem actual_weight (c : ClassicalFacts H) (ha : 0 < a) (hr : 0 ≤ R)
    (hl : 1/2 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, 0 < h → ∀ E : ℝ, a ≤ Real.sqrt E →
      ∀ x : Plane, ‖x‖ ≤ R → ∃ w : Signal,
        (∀ᵐ y : Plane, w y = (decayWeight L y:ℂ) * outRadial H h E x y) ∧
        ‖w‖ ≤ C*h^(-3/2:ℝ) := by
  obtain ⟨D,hD,hd⟩ := radial_integrable (by linarith : 2 < 1+2*L)
  let A := (4*a)⁻¹ * (1+(R+1)^(2*L))
  have hA : 0 < A := by unfold A; positivity
  refine ⟨Real.sqrt (A*D),by positivity,?_⟩
  intro h hh E hE x hx
  let f (y : Plane) := (decayWeight L y:ℂ) * outRadial H h E x y
  have hm : Measurable f := (show Measurable (fun y => (decayWeight L y:ℂ)) by
    unfold decayWeight spatialBracket; fun_prop).mul (out_measurable c hh E x)
  have hbd : ∀ᵐ y : Plane, ‖f y‖^2 ≤ A*(h⁻¹)^3*radialEnvelope x L y := by
    filter_upwards [show ∀ᵐ y : Plane, y ≠ x from ae_iff.mpr (by simp)] with y hy
    have hw : 0 ≤ decayWeight L y := Real.rpow_nonneg
      (zero_le_one.trans (bracket_one _)) _
    dsimp only [f]
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_left (out_point c hh ha hE hy) (sq_nonneg _)).trans ?_
    have hq := mul_le_mul_of_nonneg_left (radial_control hl hx y)
      (show 0 ≤ (4*a)⁻¹*(h⁻¹)^3 by positivity)
    unfold A
    convert hq using 1 <;> ring
  have hi := ((hd x).1.const_mul (A*(h⁻¹)^3))
  have ht : Integrable (fun y => ‖f y‖^2) :=
    hi.mono_nonneg (hm.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) hbd
  have h₂ := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ht
  let w := h₂.toLp f
  have hw : ∀ᵐ y : Plane, w y = f y := h₂.coeFn_toLp
  refine ⟨w,hw,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  have he : ‖w‖^2 = ∫ y, ‖f y‖^2 := by
    rw [space_mass]
    exact integral_congr_ae (hw.mono fun _ h => congrArg (fun a : ℂ => ‖a‖^2) h)
  rw [he]
  refine (integral_mono_ae ht hi hbd).trans ?_
  have hpow : (h^(-3/2:ℝ))^2 = (h⁻¹)^3 := by
    rw [← Real.rpow_two,← Real.rpow_mul hh.le,show (-3/2:ℝ)*2 = -((3:ℕ):ℝ) by norm_num,
      Real.rpow_neg hh.le,Real.rpow_natCast,inv_pow]
  rw [integral_const_mul,mul_pow,Real.sq_sqrt (by positivity),hpow]
  exact (mul_le_mul_of_nonneg_left (hd x).2 (by positivity : 0 ≤ A*(h⁻¹)^3)).trans_eq
    (by ring)

#print axioms out_field
#print axioms out_point
#print axioms actual_weight
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
