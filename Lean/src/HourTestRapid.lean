import HourComplementTest
import HourGramFields
import HourCStaticClosure

/- One fixed symbol suffices for every order of the complement
estimate. It depends on the observation disk and propagation time. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology Real InnerProduct ComplexConjugate
open Helmholtz.P1S4Actual (Pure fixedOp)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Profile (Profile)
variable {S h T : ℝ} {B : Symbol} {g : Signal} {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ}

def Localization (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (T S : ℝ) (B : Symbol) :=
  ∀ n : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
    ∀ f : Signal, Inside S f →
      ‖(1-fixedOp B h) (P1S4Resolvent.operator m χ h t f)‖ ≤ D*h^n*‖f‖

theorem localized_symbol (ref : StaticConstruction.ClassicalRules)
    (M : Motion m) (H : Profile χ) (hs : 4 ≤ S) (ht : 0 ≤ T) :
    ∃ B : Symbol, Pure B ∧ Localization m χ T S B := by
  obtain ⟨θ,hθ,hk,hr⟩ := Terminal.global_window (StaticConstruction.symbol_rules ref)
    M.smooth M.unique M.solves H (show 0 < S by linarith) ht
  refine ⟨Function.curry θ,⟨?_,?_⟩,hr⟩
  · simpa using hθ
  · simpa using hk

theorem defect_matrix (hg : Inside 3 g) (f : Signal) (B : Symbol) (h S : ℝ) :
    ‖inner ℂ (defectTest S h B g) f‖ ≤ ‖g‖ *
      (‖(1-fixedOp B h) f‖ +
       ‖restrictDisk 3 (fixedOp B h f - fixedOp B h (restrictDisk S f))‖) := by
  rw [defect_pair,show f - fixedOp B h (restrictDisk S f) =
    (1-fixedOp B h) f + (fixedOp B h f - fixedOp B h (restrictDisk S f)) by
      rw [sub_apply,ContinuousLinearMap.one_apply]; abel,inner_add_right,
    ← hg.test (fixedOp B h f - fixedOp B h (restrictDisk S f)),mul_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

theorem defect_small (H : Profile χ) (hs : 4 ≤ S) (hb : Pure B)
    (hl : Localization m χ T S B) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ g : Signal, Inside 3 g →
      smallPair m χ h T (defectTest S h B g) (C*h^n*‖g‖^2) := by
  obtain ⟨A,hA,ha⟩ := P1S4Calculus.norm_bound H.smooth.continuous H.compact
  obtain ⟨D,hD,hd⟩ := defect_bound hb S
  obtain ⟨L,hL,he⟩ := disk_leak hb hs (n+1)
  obtain ⟨J,hJ,hj⟩ := hl (n+1)
  refine ⟨(J+L*A)*D,by positivity,?_⟩
  filter_upwards [hj,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with s hu hh ht g hg t htg
  have hp : 0 < s := hh
  let v := defectTest S s B g
  let Y := P1S4Resolvent.operator m χ s t
  have hv : ‖v‖ ≤ D/s*‖g‖ := hd s ⟨hp,le_of_lt ht⟩ g hg
  have h₁ := hu t (by rw [abs_of_nonneg htg.1]; exact htg.2) v (defect_inside hs hg)
  have h₂ := (Y.le_opNorm v).trans (mul_le_mul_of_nonneg_right (ha _ s t) (norm_nonneg _))
  refine (defect_matrix hg (Y v) B s S).trans ?_
  calc
    _ ≤ ‖g‖*(J*s^(n+1)*‖v‖+L*s^(n+1)*(A*‖v‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ ((he s hp _).trans
        (mul_le_mul_of_nonneg_left h₂ (by positivity)))) (norm_nonneg _)
    _ ≤ ‖g‖*(J*s^(n+1)*(D/s*‖g‖)+L*s^(n+1)*(A*(D/s*‖g‖))) := by gcongr
    _ = _ := by rw [pow_succ];field_simp <;> ring
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
