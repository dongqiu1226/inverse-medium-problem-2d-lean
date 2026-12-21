import GeRigidIncomingIdentity

/-!
Lemma 5.3, lines 1572–1578. Classification C.
On each minimizing curve use the other medium as a competitor.
The optical-speed factor is kept inside the integral, and the test
is a continuous scalar function on the same closed disk.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

def quotient (n m : Index) : Index := fun x ↦ 1-Real.sqrt (m x)/Real.sqrt (n x)

def rayMass (n f : Index) (γ : Arc) :=
  ∫ t in (0:ℝ)..1, f (γ t)*density n γ t

def inflow (n : Index) (X : Family) (f : Index) (z : ℝ × ℝ) :=
  rayMass n f (X z.1 z.2)

def inflowSum (n m : Index) (X Y : Family) (z : ℝ × ℝ) :=
  inflow n X (quotient n m) z + inflow m Y (quotient m n) z

variable {b s p : ℝ} {x y : Plane} {n m : Index} {γ : Arc}
  {U V : Traces} {X Y : Family}

theorem quotient_cont (hn : CollarMedium b n) (hm : CollarMedium b m) :
    ContinuousOn (quotient n m) (disk b) :=
  continuousOn_const.sub (hm.1.sqrt.div hn.1.sqrt
    (fun x hx ↦ (Real.sqrt_pos.mpr (hn.2.1 x hx)).ne'))

theorem length_difference (hn : CollarMedium b n) (hm : CollarMedium b m)
    (h : Admissible b x y γ) :
    rayMass n (quotient n m) γ = length n γ - length m γ := by
  unfold length rayMass
  rw [← intervalIntegral.integral_sub (length_integrable h hn.1) (length_integrable h hm.1)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hp := Real.sqrt_pos.mpr (hn.2.1 _ (h.2.2.2 ht))
  unfold quotient density
  field_simp
  <;> ring

theorem ray_inequality (h : RayData b n U X) (hm : CollarMedium b m)
    (s : ℝ) (hp : p ∈ momentum) :
    inflow n X (quotient n m) (s,p) ≤ observe (difference b n m) U s p := by
  obtain ⟨_,hγ,_,he,_⟩ := (h.2.2 s).2.2 p hp
  change rayMass _ _ (X s p) ≤ time b n s (s+U s p) - time b m s (s+U s p)
  rw [length_difference h.1 hm hγ,he]
  exact sub_le_sub_left (competitor hγ m) _

theorem ray_both (h : RayData b n U X) (g : RayData b m V Y)
    (s : ℝ) (hp : p ∈ momentum) :
    inflowSum n m X Y (s,p) ≤ observe (difference b n m) U s p -
      observe (difference b n m) V s p := by
  have he : observe (difference b m n) V s p = -observe (difference b n m) V s p := by
    simp [observe,difference]
  rw [sub_eq_add_neg,← he]
  exact add_le_add (ray_inequality h g.1 s hp) (ray_inequality g h.1 s hp)

#print axioms quotient_cont
#print axioms length_difference
#print axioms ray_inequality
#print axioms ray_both
end Helmholtz.Simple.Rigidity
end
