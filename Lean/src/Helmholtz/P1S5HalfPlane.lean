import Helmholtz.P1S5Shear

/-!
Class C. Lemma 5.9, source/main.tex 3131–3142.
For an exterior slope the cone excludes a full open half-line of
Fourier variables. Fourier inversion in the transverse variable
gives the line identity at every intercept.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Helmholtz.Concentration Helmholtz.Concentration.Lines MeasureTheory Real Filter
open scoped FourierTransform
set_option maxHeartbeats 1450000

def Orth (s : ℝ) (f : ℝ → ℂ) := ∀ ν : ℝ, 0 < ν → (∫ x, osc (s*ν) x*f x) = 0
def Exterior (c s v : ℝ) := (s = 1 ∧ v < -c) ∨ (s = -1 ∧ c < v)

variable {G : Plane → ℂ} {c s v ν C : ℝ} {D : ℕ}

theorem line_cont (v : ℝ) : Continuous (fun p : ℝ × ℝ => line v p.1 p.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (f:=fun p : ℝ × ℝ => ![p.2,-v*p.2+p.1]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

theorem profile_cont (hc : Continuous G) (hd : 2 ≤ D) (hC : 0 ≤ C)
    (hb : ∀ z : Plane, ‖G z‖ ≤ C*((1+|z 0|+|z 1|)^D)⁻¹) (v ν : ℝ) :
    Continuous (profile G v ν) := by
  have hi := integrable_inv_one_add_sq.const_mul C
  refine continuous_of_dominated (F:=fun y x => osc ν x*G (line v y x))
    (fun y => ?_) (fun y => Eventually.of_forall (fun x => ?_)) hi
    (Eventually.of_forall (fun x => ?_))
  · have ht : Continuous (fun x => osc ν x) := by unfold osc; fun_prop
    exact (ht.mul (hc.comp ((line_cont v).comp
      (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  · rw [norm_mul,norm_osc,one_mul]
    refine (hb _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    change ((1+|x|+|-v*x+y|)^D)⁻¹ ≤ (1+x^2)⁻¹
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    refine le_trans ?_ (pow_le_pow_right₀
      (show 1 ≤ 1+|x|+|-v*x+y| by linarith [abs_nonneg x,abs_nonneg (-v*x+y)]) hd)
    nlinarith [sq_abs x,abs_nonneg x,abs_nonneg (-v*x+y),
      mul_nonneg (abs_nonneg x) (abs_nonneg (-v*x+y))]
  exact continuous_const.mul (hc.comp ((line_cont v).comp
    (continuous_id.prodMk continuous_const)))

theorem excluded (hg : ConeDecay G c D) (hc : 0 < c) (he : Exterior c s v) (hn : 0 < ν)
    (η : ℝ) : hat G (!₂[v*η-s*ν,η]:Plane) = 0 := by
  by_contra hu
  have ht : |v*η-s*ν|/c ≤ η := hg.1 (subset_closure
    (show (!₂[v*η-s*ν,η]:Plane) ∈ Function.support (hat G) from hu))
  have hη := (div_nonneg (abs_nonneg _) hc.le).trans ht
  have hp := abs_le.mp ((div_le_iff₀ hc).mp ht)
  rcases he with ⟨rfl,hv⟩|⟨rfl,hv⟩
  · nlinarith [mul_le_mul_of_nonneg_right hv.le hη]
  nlinarith [mul_le_mul_of_nonneg_right hv.le hη]

theorem profile_fourier (hg : ConeDecay G c D) (hc : 0 < c) (he : Exterior c s v)
    (hn : 0 < ν) (hi : Integrable G volume) : 𝓕 (profile G v (s*ν)) = 0 := by
  funext t
  have hh := excluded hg hc he hn (2*π*t)
  rw [slant_formula hi] at hh
  have hp : ((2*π:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity)
  have hz := (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hp)
  rw [Real.fourier_real_eq_integral_exp_smul,Pi.zero_apply,← hz]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul]
  unfold wave
  congr 2
  push_cast
  ring

theorem orth_line (hg : ConeDecay G c D) (hc : 0 < c) (he : Exterior c s v)
    (hd : 4 ≤ D) (y : ℝ) : Orth s (fun x => G (line v y x)) := by
  intro ν hn
  obtain ⟨C,hC,hb⟩ := hg.2.2
  have hb' (z : Plane) : ‖G z‖ ≤ C*((1+|z 0|+|z 1|)^D)⁻¹ := by
    simpa using hb 0 (by omega) z
  have hi := integrable_of_decay hd hg.2.1.continuous hC.le hb'
  have hz := profile_fourier hg hc he hn hi
  have ht := profile_cont hg.2.1.continuous (by omega : 2 ≤ D) hC.le hb' v (s*ν)
  have hv := ht.fourierInv_fourier_eq (profile_integrable hi v (s*ν))
    (by rw [hz]; exact integrable_zero _ _ _)
  rw [hz] at hv
  change profile G v (s*ν) y = 0
  rw [← hv,Real.fourierInv_eq']
  apply integral_eq_zero_of_ae
  filter_upwards with x
  exact smul_zero _

#print axioms line_cont
#print axioms profile_cont
#print axioms excluded
#print axioms profile_fourier
#print axioms orth_line
end Helmholtz.P1S5Slice
end
