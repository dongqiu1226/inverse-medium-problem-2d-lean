import Helmholtz.P1S4OscJet
import Helmholtz.P1S4BundleBound

/-! Lemma 4.2, lines 895–898, C. The full row amplitude on
a fixed momentum ball after an arbitrary number of x derivatives. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mode
open scoped Real ContDiff
namespace Helmholtz.P1S4Rows

theorem symbol_slice {b : Pair → ℂ} {D : ℝ} (n : ℕ) (hb : ContDiff ℝ ∞ b)
    (hd : ∀ j ≤ n, ∀ p, ‖iteratedFDeriv ℝ j b p‖ ≤ D) (x ξ : Plane) :
    ‖iteratedFDeriv ℝ n (fun z => b (z,ξ)) x‖ ≤ (n.factorial:ℝ)*D := by
  let L := ContinuousLinearMap.inl ℝ Plane Plane
  have hl : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖(v,(0:Plane))‖ ≤ _
    simp [Prod.norm_def]
  have h₁ (y : Plane) : HasFDerivAt (fun z => (z,ξ)) L y :=
    (hasFDerivAt_id (𝕜:=ℝ) y).prodMk (hasFDerivAt_const ξ y)
  have h₂ : ContDiff ℝ ∞ (fun z : Plane => (z,ξ)) := by fun_prop
  have h := norm_iteratedFDeriv_comp_le hb h₂ (n:=n)
    (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤)) x
    (fun i hi => hd _ hi _) (fun j hj _ => affine_budget h₁ hl x j hj)
  simpa only [one_pow,mul_one,Function.comp_def] using h

def cost (n : ℕ) (D R : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1),
    (n.choose i:ℝ) * ((i.factorial:ℝ)*(2*π*R)^i) * (((n-i).factorial:ℝ)*D)

theorem row_budget {b : Pair → ℂ} {D R h : ℝ} (n : ℕ) (hb : ContDiff ℝ ∞ b)
    (hd : ∀ j ≤ n, ∀ p, ‖iteratedFDeriv ℝ j b p‖ ≤ D) (hD : 0 ≤ D)
    (hh : 0 < h) (hone : h ≤ 1) (hr : 0 < R)
    (x ξ : Plane) (hξ : ‖ξ‖ ≤ R/h) :
    ‖iteratedFDeriv ℝ n (fun z => value b h z ξ) x‖ ≤ cost n D R * (h^n)⁻¹ := by
  have hc : ContDiff ℝ n (fun z => mode z ξ) := by
    simp only [mode_eq]
    exact ((Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ n (fun z => 2*π*inner ℝ z ξ) by
        simpa only [innerSL_apply_apply,real_inner_comm ξ] using
          (contDiff_const.mul ((innerSL ℝ ξ).contDiff (n:=n)) :
            ContDiff ℝ n (fun z => 2*π*((innerSL ℝ ξ) z))))).mul contDiff_const).cexp
  have h₁ : ContDiff ℝ n (fun z : Plane => b (z,(2*π*h) • ξ)) :=
    (hb.of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).comp (by fun_prop)
  refine (norm_iteratedFDeriv_mul_le hc h₁ x le_rfl).trans ?_
  rw [cost,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h₂ := (oscillation i x ξ).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ 2*π)) i)
    (by positivity))
  have h₃ := symbol_slice (n-i) hb (fun j hj => hd j (by omega)) x ((2*π*h) • ξ)
  have h₄ : (h^i)⁻¹ ≤ (h^n)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_of_le_one hh.le hone hi')
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity)) h₃
    (norm_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ (by positivity))
  rw [← mul_div_assoc,div_pow]
  exact le_of_eq (by ring)

#print axioms symbol_slice
#print axioms row_budget
end Helmholtz.P1S4Rows
end
