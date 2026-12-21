import WaWeight

/-! Lemma 2.2. Norm bounds on fixed smooth data and the physical C¹
coefficient give a common multiplier budget for a whole neighborhood. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)

def budget (a B N : ℝ) := B/a + B + (B/a)*(N/a)

variable {m f γ : Coef} {a B N : ℝ} {x : Node}

theorem minus_cost (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans_eq (by rw [abs_neg])

theorem ratio_cost (ha : 0 < a) {z b r : ℝ} (hb : a ≤ b) (hz : |z| ≤ r) :
    |z/b| ≤ r/a := by
  rw [abs_div,abs_of_pos (ha.trans_le hb)]
  exact div_le_div₀ ((abs_nonneg _).trans hz) hz ha hb

theorem dir_cost {g : Coef} {D : ℝ} (hd : ‖fderiv ℝ g x‖ ≤ D) (y : Node) :
    |fderiv ℝ g x y| ≤ D*‖y‖ := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ g x).le_opNorm y).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

theorem dir_ratio (ha : 0 < a) (hb : a ≤ m x) {g : Coef} {D : ℝ}
    (hd : ‖fderiv ℝ g x‖ ≤ D) (y : Node) :
    |fderiv ℝ g x y/m x| ≤ D/a*‖y‖ :=
  (ratio_cost ha hb (dir_cost hd y)).trans_eq (by ring)

theorem profile_parts (h : profileSize f γ x ≤ B) :
    ‖fderiv ℝ f x‖ ≤ B ∧ |traceHess f x| ≤ B ∧ ‖fderiv ℝ (traceHess f) x‖ ≤ B ∧
    |γ x| ≤ B ∧ ‖fderiv ℝ γ x‖ ≤ B := by
  unfold profileSize at h
  have h₁ := norm_nonneg (fderiv ℝ f x)
  have h₂ := abs_nonneg (traceHess f x)
  have h₃ := norm_nonneg (fderiv ℝ (traceHess f) x)
  have h₄ := abs_nonneg (γ x)
  have h₅ := norm_nonneg (fderiv ℝ γ x)
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem weight_size (ha : 0 < a) (hb : a ≤ m x)
    (hB : 0 ≤ B) (hN : 0 ≤ N) (h : profileSize f γ x ≤ B) :
    |weight m f γ x| ≤ budget a B N := by
  obtain ⟨_,ht,_,hg,_⟩ := profile_parts h
  have hh := ratio_cost ha hb ht
  unfold weight budget
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hu := (minus_cost _ _).trans (add_le_add hh hg)
  linarith [abs_nonneg (traceHess f x/m x-γ x),
    (by positivity : 0 ≤ (B/a)*(N/a))]

theorem derivative_size (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ γ)
    (hm : ContDiff ℝ 1 m) (ha : 0 < a) (hb : ∀ x, a ≤ m x) (hn : ‖fderiv ℝ m x‖ ≤ N)
    (hB : 0 ≤ B) (hN : 0 ≤ N) (h : profileSize f γ x ≤ B) (y : Node) :
    |fderiv ℝ (weight m f γ) x y| ≤ budget a B N * ‖y‖ := by
  obtain ⟨_,ht,hdt,_,hdg⟩ := profile_parts h
  have h₁ := ratio_cost ha (hb x) ht
  have h₂ := dir_ratio ha (hb x) hdt y
  have h₃ := dir_ratio ha (hb x) hn y
  have h₄ := dir_cost hdg y
  have hp := mul_le_mul h₁ h₃ (abs_nonneg _) (by positivity : 0 ≤ B/a)
  rw [← abs_mul] at hp
  rw [weight_deriv hf hg hm (fun t ↦ ha.trans_le (hb t)),abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (minus_cost _ _).trans
  apply (add_le_add ((minus_cost _ _).trans (add_le_add h₂ hp)) h₄).trans
  unfold budget
  linarith [show 0 ≤ (B/a+B+(B/a)*(N/a))*‖y‖ by positivity]

#print axioms minus_cost
#print axioms ratio_cost
#print axioms dir_cost
#print axioms dir_ratio
#print axioms profile_parts
#print axioms weight_size
#print axioms derivative_size
end Helmholtz.WaveWindow.Control
end
