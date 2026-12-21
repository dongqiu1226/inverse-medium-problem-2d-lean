import CoSmoothingPowers

/- Eq. fieldsmooth, first inequality. The second branch uses only
the L² size of q and the established smoothed angular row bound.
The local field is extended by zero. On the support of q the
representation agrees with the actual total field. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

def sourceFor (n m : Medium) (v u : Space) : Prop :=
  ∀ᵐ x : Plane, u x = ((m x - n x:ℝ):ℂ) * v x

def sourcePrior (n m : Medium) (h Q : ℝ) : Prop :=
  (∀ x : Plane, |m x - n x| ≤ Q*(h^rho)^2) ∨
  ∃ q : Space, (∀ᵐ x : Plane, q x = ((m x - n x:ℝ):ℂ)) ∧
    ‖q‖ ≤ Q*(h^rho)^(5/2:ℝ)

theorem dominated_signal {u v : Space} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ᵐ x : Plane, ‖u x‖ ≤ D*‖v x‖) : ‖u‖ ≤ D*‖v‖ := by
  have hu : ‖u‖ ≤ ‖(D:ℂ) • v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h,Lp.coeFn_smul (D:ℂ) v] with x hx he
    rw [he,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    exact hx
  rwa [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd] at hu

theorem eval_le (r g : CircleL2) (B : ℝ) (hb : ‖r‖ ≤ B) :
    ‖evalRow r g‖ ≤ (B/(2*Real.pi))*‖g‖ := by
  have hp := Real.pi_pos
  rw [evalRow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (div_le_div_of_nonneg_right (norm_inner_le_norm r g) (by positivity)).trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    (by positivity)

def sourceCost (Q C B a : ℝ) := Q*((C/Real.sqrt a)+B/(2*Real.pi))

theorem sourceCost_nonneg {Q C B a : ℝ} (hq : 0 ≤ Q) (hc : 0 ≤ C) (hb : 0 ≤ B) :
    0 ≤ sourceCost Q C B a := by
  unfold sourceCost
  positivity

theorem source_product {n m : Medium} {V : Synthesis} {h k a C Q B : ℝ}
    {v : Total} {r : RowFamily} {g : CircleL2} {u : Space}
    (hh : 0 < h) (hs : h ≤ 1) (ha : 0 < a) (hk : 0 < k) (hl : a ≤ h*k)
    (hc : 0 ≤ C) (hq : 0 ≤ Q) (hb : 0 ≤ B)
    (hv : ‖V‖ ≤ C/Real.sqrt k) (hsr : sourceFor n m (V g) u)
    (hre : ∀ᵐ x : Plane, m x ≠ n x → V g x = synthesisValue v g x)
    (hang : ∀ x, m x ≠ n x → anglesOf v r x ∧ ‖r x‖ ≤ B)
    (hprior : sourcePrior n m h Q) :
    ‖u‖ ≤ sourceCost Q C B a * h^(2+mu)*‖g‖ := by
  have hpi := Real.pi_pos
  have h₀ : Q*(C/Real.sqrt a) ≤ sourceCost Q C B a :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hq
  have h₁ : Q*(B/(2*Real.pi)) ≤ sourceCost Q C B a :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hq
  rcases hprior with hsup | ⟨q,hq',hL⟩
  · have hpoint : ∀ᵐ x : Plane, ‖u x‖ ≤ Q*(h^rho)^2*‖V g x‖ := by
      filter_upwards [hsr] with x hx
      rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hsup x) (norm_nonneg _)
    calc
      _ ≤ Q*(h^rho)^2*‖V g‖ := dominated_signal (by positivity) hpoint
      _ ≤ Q*(h^rho)^2*((C/Real.sqrt a)*Real.sqrt h*‖g‖) :=
        mul_le_mul_of_nonneg_left (scaled_synthesis hc ha hk hh hl hv g) (by positivity)
      _ = Q*(C/Real.sqrt a) * ((h^rho)^2 * Real.sqrt h) * ‖g‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h₀ (power_c11 hh hs)
        (by positivity) (sourceCost_nonneg hq hc hb)) (norm_nonneg _)
  have hpoint : ∀ᵐ x : Plane, ‖u x‖ ≤ ((B/(2*Real.pi))*‖g‖)*‖q x‖ := by
    filter_upwards [hsr,hre,hq'] with x hx he he'
    rw [hx,← he',norm_mul,mul_comm ‖q x‖]
    by_cases heq : m x = n x
    · simp [he',heq]
    obtain ⟨hf,hr⟩ := hang x heq
    rw [he heq,angular_pairing hf]
    exact mul_le_mul_of_nonneg_right (eval_le _ _ B hr) (norm_nonneg _)
  rw [power_h52 hh] at hL
  calc
    _ ≤ ((B/(2*Real.pi))*‖g‖)*‖q‖ := dominated_signal (by positivity) hpoint
    _ ≤ ((B/(2*Real.pi))*‖g‖)*(Q*h^(2+mu)) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    _ = Q*(B/(2*Real.pi))*h^(2+mu)*‖g‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (by positivity)) (norm_nonneg _)

#print axioms dominated_signal
#print axioms eval_le
#print axioms sourceCost_nonneg
#print axioms source_product
end Helmholtz.Paper.SmoothRows
end
