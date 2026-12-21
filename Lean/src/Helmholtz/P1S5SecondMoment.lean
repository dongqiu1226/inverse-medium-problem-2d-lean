import Helmholtz.P1S5ResponsePair
import Helmholtz.P1S5HOne

/-!
Class C. Lemma 5.5, source/main.tex 1659–1678.
Repeated equal-step differences in L² give the fourth Fourier moment
via Fatou and Plancherel. No classical Hessian of the input is used.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S5Kernel
open Helmholtz.Interfaces.RayCompactness MeasureTheory Filter Real
open scoped Topology
set_option maxHeartbeats 1200000

def Repeated (f : Contrast) (B : ℝ) : Prop :=
  ∀ j : Fin 2, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∃ g h : Contrast, Integrable (⇑g) volume ∧ Integrable (⇑h) volume ∧ ‖h‖ ≤ B ∧
      (∀ᵐ x ∂volume, g x = t⁻¹*(f (x+t • direction j)-f x)) ∧
      (∀ᵐ x ∂volume, h x = t⁻¹*(g (x+t • direction j)-g x))

def repeatedWave (f : Contrast) (j : Fin 2) (ξ : Plane) := (factor j ξ)^2 * freq f ξ

theorem repeated_eq (f : Contrast) (j : Fin 2) (ξ : Plane) :
    ‖repeatedWave f j ξ‖^2 = (2*π)^4 * (|ξ j|^4 * mass (freq f) ξ) := by
  rw [repeatedWave,norm_mul,norm_pow,mul_pow,factor,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π),mass]
  ring

variable {f : Contrast} {B : ℝ}

theorem repeated_int (hf : Integrable (⇑f) volume) (hd : Repeated f B) (j : Fin 2) :
    Integrable (fun ξ => ‖repeatedWave f j ξ‖^2) := by
  let t := fun n : ℕ => 1 / ((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht' (n : ℕ) : t n ≤ 1 := div_le_self zero_le_one (by simp)
  have hl : Tendsto t atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (ht n).ne'⟩
  choose g h hg hh hb he he' using fun n => hd j (t n) (ht n) (ht' n)
  have hm : Continuous (factor j) := by unfold factor; fun_prop
  have ha : Measurable (repeatedWave f j) :=
    (hm.measurable.pow_const 2).mul (Lp.stronglyMeasurable (freq f)).measurable
  refine (fatou_l2 (g:=fun n => freq (h n)) ha (fun n => (freq_norm _).trans_le (hb n)) ?_).1
  filter_upwards [lift_fourier hf,ae_all_iff.mpr (fun n => lift_fourier (hh n))]
    with ξ hξ hx
  refine (((phase_limit j ξ).comp hl |>.pow 2).mul_const (freq f ξ)).congr ?_
  intro n
  change slope (phase j ξ) 0 (t n)^2 * freq f ξ = _
  rw [hξ,hx n,diff_fourier (hg n) (he' n),diff_fourier hf (he n),pow_two,mul_assoc]

theorem repeated_power (hf : Integrable (⇑f) volume) (hd : Repeated f B) :
    Integrable (power 4 (freq f)) := by
  have h (j : Fin 2) : Moment 3 j (mass (freq f)) := by
    have hi := repeated_int hf hd j
    simp_rw [repeated_eq] at hi
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : (2*π)^4 ≠ 0)) _).mp hi
  exact radial_moment (mass_density (freq f)) h

#print axioms repeated_eq
#print axioms repeated_int
#print axioms repeated_power
end Helmholtz.P1S5Gain
end
