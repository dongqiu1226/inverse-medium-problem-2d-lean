import Mathlib.Analysis.ODE.Gronwall
import Helmholtz.P1S6Variation

/-! Lemma 6.3, lines 2513–2555. Class C. Differentiated flow estimates from the Hamilton equation. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem bound_exp {B K Y t : ℝ} (hK : 1 ≤ K) (hY : 0 ≤ Y) (ht : 0 ≤ t) :
    gronwallBound B K Y t ≤ (B+Y) * Real.exp (K*t) := by
  have hp := zero_lt_one.trans_le hK
  rw [gronwallBound_of_K_ne_0 hp.ne',add_mul]
  have he := Real.one_le_exp (mul_nonneg hp.le ht)
  exact add_le_add le_rfl (mul_le_mul (div_le_self hY hK)
    (sub_le_self _ zero_le_one) (sub_nonneg.mpr he) hY)

theorem bound_step {n : ℕ} {f : ℝ → E → F} {g : F → F}
    {x : E} {T K C D B : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ g)
    (ode : ∀ t y, HasDerivAt (fun s => f s y) (g (f t y)) t)
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (init : ‖iteratedFDeriv ℝ (n+1) (f 0) x‖ ≤ B)
    (jac : ∀ t ∈ Icc 0 T, ‖fderiv ℝ g (f t x)‖ ≤ K)
    (force : ∀ t ∈ Icc 0 T, ∀ i, i ≤ n → ‖iteratedFDeriv ℝ (i+1) g (f t x)‖ ≤ C)
    (prev : ∀ t ∈ Icc 0 T, ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (f t) x‖ ≤ D^i)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖iteratedFDeriv ℝ (n+1) (f t) x‖ ≤
      (B + tailCost n * C * D^(n+1)) * Real.exp (K*T) := by
  have hB := (norm_nonneg _).trans init
  have hY := mul_nonneg (mul_nonneg (tail_nonneg n) hC) (pow_nonneg hD (n+1))
  have hd (s : ℝ) := higher (n+1) hf (v := fun u => g ∘ f u) ode s x
  refine (norm_le_gronwallBound_of_norm_deriv_right_le
    (K:=K) (ε:=tailCost n * C * D^(n+1)) (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) init ?_ t ht).trans ?_
  · intro s hs
    have h := Ico_subset_Icc_self hs
    have fs : ContDiff ℝ ∞ (f s) := hf.comp (contDiff_const.prodMk contDiff_id)
    exact (leading hg fs (force s h) (prev s h)).trans (add_le_add
      (mul_le_mul_of_nonneg_right (jac s h) (norm_nonneg _)) le_rfl)
  · rw [sub_zero]
    exact ((gronwallBound_mono hB hY (zero_le_one.trans hK)) ht.2).trans
      (bound_exp hK hY (ht.1.trans ht.2))

#print axioms bound_exp
#print axioms bound_step
end Helmholtz.Instability.P1Flow

