import Helmholtz.P1S4Zoom
import Helmholtz.P1S4Energy

/-! Lemma 4.4, C. Exact change of Hamiltonian trajectories
under a translation and a positive space-time dilation.
Momentum is unchanged in these coordinates. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.P1S4Local

def outward (y : Plane) (L : ℝ) (z : Pair) := (y+L • z.1,z.2)

def inward (y : Plane) (L : ℝ) (z : Pair) := (L⁻¹ • (z.1-y),z.2)

variable {a : Plane → ℝ} {y : Plane} {L : ℝ} {z : Pair} {u : ℝ → Pair}

theorem in_out (hL : 0 < L) (y : Plane) (z : Pair) :
    inward y L (outward y L z) = z := by
  simp only [outward,inward,add_sub_cancel_left,inv_smul_smul₀ hL.ne',Prod.mk.eta]

theorem out_in (hL : 0 < L) (y : Plane) (z : Pair) :
    outward y L (inward y L z) = z := by
  simp only [outward,inward,smul_inv_smul₀ hL.ne']
  exact Prod.ext (by dsimp; abel) rfl

theorem to_zoom (ha : Differentiable ℝ a) (hL : 0 < L)
    (hu : Trajectory a (outward y L z) u) :
    Trajectory (zoom a y L) z (fun t => inward y L (u (L*t))) := by
  refine ⟨by simp only [mul_zero,hu.1,in_out hL],?_⟩
  intro t
  obtain ⟨hx,hξ⟩ := P1S4Energy.components hu (L*t)
  have ht : HasDerivAt (fun s => L*s) L t := by
    simpa using (hasDerivAt_id' t).const_mul L
  have h₁ := ((hx.scomp t ht).sub_const y).const_smul L⁻¹
  have h₂ := hξ.scomp t ht
  have he : y + L • (L⁻¹ • ((u (L*t)).1-y)) = (u (L*t)).1 := by
    rw [smul_inv_smul₀ hL.ne']
    abel
  simp only [inward,Hamilton,zoom_grad ha,zoom,he]
  apply HasDerivAt.prodMk
  · simpa only [Function.comp_def,Pi.smul_def,inv_smul_smul₀ hL.ne'] using! h₁
  · simpa only [Function.comp_def,smul_comm L] using! h₂

#print axioms in_out
#print axioms out_in
#print axioms to_zoom
end Helmholtz.P1S4Local
end
