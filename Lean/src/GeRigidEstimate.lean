import GeRigidInflow

/-!
Lemma 5.3, lines 1557–1581. Classification C.
The two boundary energy terms agree by Fubini with the same
unnormalized arclength on each side. The result has the exact
constant 2π and the physical disk B_b.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

open Helmholtz.Simple.PhaseLift (boxMass energy Joint)
open Helmholtz.Simple.ContinuousBand (box_eq endpoints)

variable {b L : ℝ} {n m : Index} {U V w : Traces} {X Y : Family}

theorem cross_energy (hw : ContDiff ℝ 2 (Function.uncurry w)) (hl : 0 ≤ L) :
    -boxMass L (mixed w) ≤ energy L (entryRate w) := by
  let f := fun x y ↦ entryRate w x y^2
  let g := fun x y ↦ entryRate w y x^2
  have hf : Joint f := (rate_joint hw).pow 2
  have hg : Joint g := hf.comp continuous_swap
  obtain ⟨ha,he⟩ := box_eq hf hl
  obtain ⟨hb,hq⟩ := box_eq hg hl
  obtain ⟨hc,hr⟩ := box_eq (joint_mixed hw) hl
  change Integrable (fun z : ℝ × ℝ ↦ f z.1 z.2) (endpoints L) at ha
  change Integrable (fun z : ℝ × ℝ ↦ g z.1 z.2) (endpoints L) at hb
  have ht : (∫ z, g z.1 z.2 ∂endpoints L) = ∫ z, f z.1 z.2 ∂endpoints L := by
    rw [integral_prod _ hb,integral_prod_symm _ ha]
  have hi : (∫ z, (-2:ℝ)*mixed w z.1 z.2 ∂endpoints L) ≤
      ∫ z, f z.1 z.2 + g z.1 z.2 ∂endpoints L := by
    apply integral_mono (hc.const_mul _) (ha.add hb)
    rintro ⟨s,t⟩
    change (-2:ℝ)*mixed w s t ≤ f s t + g s t
    unfold f g mixed
    nlinarith [sq_nonneg (entryRate w s t+entryRate w t s)]
  rw [integral_const_mul,integral_add ha hb,ht,he,hr] at hi
  change -boxMass L (mixed w) ≤ boxMass L f
  linarith

/-- Paper, Lemma 5.3, lines 1557–1581. The remaining geometric inputs
are the ordinary single-metric lens data and the classical incoming
Santaló equality for all continuous tests on the closed disk. -/
theorem rigidity (hb : 1 < b) (h : RayData b n U X) (g : RayData b m V Y)
    (hs : SantaloFormula b n X) (ht : SantaloFormula b m Y) :
    2*π*(∫ x in ball (0:Plane) b, (Real.sqrt (n x)-Real.sqrt (m x))^2) ≤
      energy (circulation b) (entryRate (difference b n m)) :=
  (mixed_bound h g hb hs ht).trans
    (cross_energy (h.gap g hb) (circulation_pos (zero_lt_one.trans hb)).le)

#print axioms cross_energy
#print axioms rigidity
end Helmholtz.Simple.Rigidity
end
