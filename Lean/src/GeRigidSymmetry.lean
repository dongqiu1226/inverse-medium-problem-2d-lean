import GeRigidCollar

/-!
Lemma 5.3, lines 1557–1581. Classification C.
Symmetry is proved on the infimum over admissible paths and the
arclength period is computed on the circle of radius b.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {b s t : ℝ} {x y : Plane} {n m : Index} {γ : Arc}

def back (γ : Arc) : Arc := fun t ↦ γ (1-t)

theorem back_map : MapsTo (fun t ↦ 1-t) seg seg := by
  intro t ht
  exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

theorem reversible (h : Admissible b x y γ) : Admissible b y x (back γ) := by
  refine ⟨h.1.comp ?_ back_map,?_,?_,h.2.2.2.comp back_map⟩
  · apply ContDiff.contDiffOn
    fun_prop
  · simpa [back] using h.2.2.1
  · simpa [back] using h.2.1

theorem back_speed (h : Admissible b x y γ) (ht : t ∈ seg) :
    spd (back γ) t = spd γ (1-t) := by
  have hh : HasDerivWithinAt (fun u : ℝ ↦ 1-u) (-1) seg t :=
    ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt
  have hg := (h.1.differentiableOn one_ne_zero (1-t) (back_map ht)).hasDerivWithinAt
  have hd : HasDerivWithinAt (back γ) ((-1:ℝ) • derivWithin γ seg (1-t)) seg t :=
    hg.scomp t hh back_map
  rw [spd,hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  simp [spd]

theorem back_length (h : Admissible b x y γ) (n : Index) :
    length n (back γ) = length n γ := by
  let f (u : ℝ) := Real.sqrt (n (γ u))*spd γ u
  calc
    _ = ∫ t in (0:ℝ)..1, f (1-t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro t ht
      dsimp only
      rw [back_speed h ht]
      rfl
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left f]
      simp [f,length]

theorem disk_symmetric (b : ℝ) (x y : Plane) (n : Index) :
    distance b x y n = distance b y x n := by
  unfold distance
  congr 1
  ext L
  constructor
  · rintro ⟨γ,h,rfl⟩
    exact ⟨back γ,reversible h,(back_length h n).symm⟩
  · rintro ⟨γ,h,rfl⟩
    exact ⟨back γ,reversible h,(back_length h n).symm⟩

theorem difference_symmetric (b : ℝ) (n m : Index) (s t : ℝ) :
    difference b n m s t = difference b n m t s := by
  unfold difference time
  rw [disk_symmetric _ _ _ n,disk_symmetric _ _ _ m]

theorem arc_period (hb : 0 < b) :
    Function.Periodic (boundaryPoint b) (circulation b) := by
  intro x
  have hh : (x+circulation b)/b = x/b + 2*π := by
    unfold circulation
    field_simp
  simp [boundaryPoint,hh,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem periodic_difference (hb : 0 < b) (n m : Index) (s : ℝ) :
    Function.Periodic (difference b n m s) (circulation b) := by
  intro t
  unfold difference time
  rw [arc_period hb t]

#print axioms back_map
#print axioms reversible
#print axioms back_speed
#print axioms back_length
#print axioms disk_symmetric
#print axioms difference_symmetric
#print axioms arc_period
#print axioms periodic_difference
end Helmholtz.Simple.Rigidity
end
