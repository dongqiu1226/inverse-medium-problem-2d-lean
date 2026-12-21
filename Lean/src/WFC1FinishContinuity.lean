import WFC1FinishZero
import HourCHomogeneous

/-! The finite seminorm estimate on masked compact kernels follows
from the ordinary left symbol bound. Use one fixed disk for all
backgrounds and restore the input seminorm by homogeneity. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol

variable {M : Model ℂ} {s : ℝ} {f : Full} {T : P1Off.Op X}

theorem LeftKernel.scale (h : LeftKernel s f T) (b : ℝ) :
    LeftKernel s (b • f) (b • T) := by
  intro x
  obtain ⟨g,hg,he⟩ := h x
  refine ⟨scaleTest (b:ℂ) g,?_,?_⟩
  · rw [insert_scale,Complex.coe_smul,hg,LinearMap.smul_apply] <;> rfl
  intro z
  change (b:ℂ) * g.val z = _
  rw [he]
  simp only [superpose,evaluate,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  ring

theorem CompactSymbol.fixed_scale (bg : M.Background) (h : CompactSymbol M f) (b : ℝ) :
    CompactAt (Metric.closedBall (0:ℂ) (1/2)) (b • f) := by
  refine ⟨⟨contDiff_const.smul h.1.1,?_⟩,?_⟩
  · intro x hx
    have hz : position x.1 ∉ tsupport M.χ := fun hz => hx ((order_support bg).2 hz)
    rw [Pi.smul_apply,h.1.2 _ hz,smul_zero]
  intro x hx
  rw [Pi.smul_apply,h.2 _ hx,smul_zero]

theorem normalized_control {j : ℕ} {B : ℝ} (hb : 0 < B) (hf : ContDiff ℝ ∞ f)
    (h : GlobalBound j B f) : GlobalBound j 1 (B⁻¹ • f) := by
  intro α hα n hn x y
  rw [jet_scalar hf,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hb).le,
    inv_mul_le_iff₀ hb,mul_one]
  exact h α hα n hn x y

theorem OrdinaryLeft.continuity (L : OrdinaryLeft) : CalderonVaillancourt := by
  let D := Metric.closedBall (0:ℂ) (1/2)
  have hd : OrderSupport D := ⟨Metric.isClosed_closedBall,Subset.rfl⟩
  obtain ⟨c,_,mask⟩ := L.mask D hd (mask_one hd)
  obtain ⟨d,bound⟩ := L.bound
  obtain ⟨C,hC,h⟩ := bound |c.cost d 1| (abs_nonneg _)
  refine ⟨c.order d,C,hC,?_⟩
  intro M bg s hs hu f T hf hT B hB hfB x
  have hc : IsClosed {b : ℝ | ‖T x‖ ≤ C*b*‖x‖} :=
    isClosed_le continuous_const (by fun_prop)
  have hm : B ∈ closure (Ioi B) := by simp [closure_Ioi]
  refine closure_minimal ?_ hc hm
  intro b hb
  change B < b at hb
  change ‖T x‖ ≤ C*b*‖x‖
  have hp := hB.trans_lt hb
  obtain ⟨g,hg,control,_⟩ := mask s hs hu _ _ (hf.fixed_scale bg b⁻¹) (hT.scale b⁻¹)
  have hf' := normalized_control hp hf.1.1 (hfB.raise hb.le)
  have he := h D hd s hs hu _ g hg (control d 1 zero_le_one hf') x
  rw [LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    inv_mul_le_iff₀ hp,mul_left_comm b C,← mul_assoc] at he
  exact he

#print axioms OrdinaryLeft.continuity
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
