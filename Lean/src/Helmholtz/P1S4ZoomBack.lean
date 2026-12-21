import Helmholtz.P1S4ZoomFlow
import Helmholtz.P1S4Flow

/-! Lemma 4.4, C. The inverse change of space and time and
the resulting preservation of complete trajectory uniqueness. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Flow
namespace Helmholtz.P1S4Local

variable {a : Plane → ℝ} {y : Plane} {L : ℝ} {z : Pair} {u : ℝ → Pair}

theorem from_zoom (ha : Differentiable ℝ a) (hL : 0 < L)
    (hu : Trajectory (zoom a y L) z u) :
    Trajectory a (outward y L z) (fun t => outward y L (u (L⁻¹*t))) := by
  let w := -(L⁻¹ • y)
  have hh : Differentiable ℝ (zoom a y L) :=
    ha.comp (show Differentiable ℝ (fun x => y+L • x) by fun_prop)
  have he (p : Pair) : outward w L⁻¹ (outward y L p) = p := by
    simp [outward,w,smul_add,inv_smul_smul₀ hL.ne']
  have hf : inward w L⁻¹ = outward y L := by
    funext p
    simp only [inward,outward,w,inv_inv,sub_neg_eq_add,smul_add,smul_inv_smul₀ hL.ne',add_comm]
  have hg : zoom (zoom a y L) w L⁻¹ = a := by
    funext x
    simp [zoom,w,smul_add,smul_inv_smul₀ hL.ne']
  have hv := to_zoom (z:=outward y L z) (y:=w) hh (inv_pos.mpr hL)
    (show Trajectory (zoom a y L) (outward w L⁻¹ (outward y L z)) u by rwa [he])
  rwa [hg,hf] at hv

theorem complete_zoom (ha : Differentiable ℝ a) (hc : Complete a) (y : Plane) (hL : 0 < L) :
    Complete (zoom a y L) := by
  intro z
  obtain ⟨w,hw,huniq⟩ := hc (outward y L z)
  refine ⟨_,to_zoom ha hL hw,?_⟩
  intro u hu
  have he := huniq _ (from_zoom ha hL hu)
  funext t
  simp only [← he,inv_mul_cancel_left₀ hL.ne',in_out hL]

#print axioms from_zoom
#print axioms complete_zoom
end Helmholtz.P1S4Local
end
