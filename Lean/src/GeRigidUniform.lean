import GeRigidPhysical

/-!
Lemmas 5.2–5.4, lines 1475–1477 and 1585–1600. Classification C.
A common Euclidean strip on the whole positive family. Its radius
depends only on b and a common lower bound for the optical speed.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

open Helmholtz.Concentration (chord)
open Helmholtz.Simple.PhaseLift (Phase)

def radius (b p : ℝ) := min (b-1) (p*(b-1))/2
def floorAt (b p : ℝ) (n : Index) := ∀ z ∈ disk b, p ≤ Real.sqrt (n z)
def ceilingAt (b P : ℝ) (n : Index) := ∀ z ∈ disk b, n z ≤ P

variable {b p ρ P : ℝ} {n m : Index}

theorem radius_pos (hb : 1 < b) (hp : 0 < p) : 0 < radius b p :=
  div_pos (lt_min (sub_pos.mpr hb) (mul_pos hp (sub_pos.mpr hb))) zero_lt_two

theorem boundary_mem (hb : 0 < b) (s : ℝ) : boundaryPoint b s ∈ disk b := by
  simp [disk,mem_closedBall,boundary_radius hb]

theorem uniform_strip (hb : 1 < b) (hp : 0 < p)
    (hn : CollarMedium b n) (hl : floorAt b p n) (hρ : ρ ≤ radius b p) :
    freeShort (boundaryPoint b) ρ (time b n) := by
  intro s t ht
  have hh := zero_lt_one.trans hb
  have he := disk_chord (boundary_mem hh s) (boundary_mem hh t)
  rw [dist_comm,dist_eq_norm] at ht ⊢
  have hu : ‖boundaryPoint b t-boundaryPoint b s‖ ≤ min (b-1) (p*(b-1)) := by
    unfold radius at hρ
    linarith
  obtain ⟨ha,hc⟩ := le_min_iff.mp hu
  refine le_antisymm ((competitor he n).trans_eq (flat_chord hn (boundary_radius hh s) ha)) ?_
  unfold time distance
  refine le_csInf ?_ ?_
  · exact ⟨_,_,he,rfl⟩
  rintro L ⟨γ,hγ,rfl⟩
  exact collar_lower hn (boundary_radius hh s) hp hl hc hγ

theorem time_bounds (hb : 1 < b) (hn : CollarMedium b n) (hP : ceilingAt b P n)
    (s t : ℝ) : time b n s t ∈ Icc 0 (Real.sqrt P*(2*b)) := by
  have hp := zero_lt_one.trans hb
  let x := boundaryPoint b s
  let y := boundaryPoint b t
  have hc := disk_chord (boundary_mem hp s) (boundary_mem hp t)
  have hd : ‖y-x‖ ≤ 2*b := by
    refine (norm_sub_le y x).trans ?_
    unfold x y
    rw [boundary_radius hp t,boundary_radius hp s,two_mul]
  constructor
  · unfold time distance
    refine le_csInf ?_ ?_
    · exact ⟨_,_,hc,rfl⟩
    rintro L ⟨γ,_,rfl⟩
    exact intervalIntegral.integral_nonneg_of_forall zero_le_one
      (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  apply (competitor hc n).trans
  have hi : IntervalIntegrable (fun _ : ℝ ↦ Real.sqrt P*(2*b)) volume 0 1 :=
    intervalIntegrable_const
  have hh := intervalIntegral.integral_mono_on zero_le_one (length_integrable hc hn.1) hi
  have hv : length n (chord x y) ≤ ∫ _u in (0:ℝ)..1, Real.sqrt P*(2*b) := by
    apply hh
    intro u hu
    have he : derivWithin (chord x y) seg u = y-x :=
      Helmholtz.Concentration.BTwo.chord_velocity x y hu
    exact mul_le_mul (Real.sqrt_le_sqrt (hP _ (hc.2.2.2 hu)))
      (show spd (chord x y) u ≤ 2*b by unfold spd; rwa [he])
      (norm_nonneg _) (Real.sqrt_nonneg _)
  simpa using hv

#print axioms radius_pos
#print axioms boundary_mem
#print axioms uniform_strip
#print axioms time_bounds
end Helmholtz.Simple.Rigidity
end
