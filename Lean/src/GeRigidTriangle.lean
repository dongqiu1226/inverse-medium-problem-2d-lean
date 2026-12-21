import GeRigidJoin

/-!
Lemmas 5.3 and 5.9. Classification C.
The length of the joined path equals the sum of the original
lengths. The triangle inequality is for the infimum used in the
paper and does not require existence of a minimizing path.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {b t : ℝ} {x y z : Plane} {γ η : Arc} {n : Index}

theorem join_speed (h : Admissible b x y γ) (g : Admissible b y z η)
    (ht : t ∈ seg) :
    derivWithin (joined γ η) seg t =
      derivWithin (γ ∘ arrive) seg t + derivWithin (η ∘ depart) seg t := by
  have ha := timed_derivative h arrive_clock ht
  have hd := timed_derivative g depart_clock ht
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  rw [ha.derivWithin hu,hd.derivWithin hu]
  exact (ha.add (hd.sub_const (η 0))).derivWithin hu

theorem join_density (h : Admissible b x y γ) (g : Admissible b y z η)
    (n : Index) (ht : t ∈ seg) :
    density n (joined γ η) t = density n (γ ∘ arrive) t + density n (η ∘ depart) t := by
  have hd := (timed_derivative g depart_clock ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)
  have ha := (timed_derivative h arrive_clock ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)
  rw [density,density,density,spd,spd,spd,join_speed h g ht]
  rcases stop_split t with ⟨he,hz⟩|⟨he,hz⟩
  · rw [hd,hz]
    simp [joined,he]
  · rw [ha,hz]
    have hv : joined γ η t = (η ∘ depart) t := by
      rw [joined,he,h.2.2.1,g.2.1,Function.comp_apply]
      abel
    simp [hv]

theorem join_length (h : Admissible b x y γ) (g : Admissible b y z η)
    (hn : ContinuousOn n (disk b)) :
    length n (joined γ η) = length n γ + length n η := by
  rw [← timed_length h arrive_clock hn,← timed_length g depart_clock hn]
  unfold length
  rw [← intervalIntegral.integral_add (length_integrable (timed_path h arrive_clock) hn)
    (length_integrable (timed_path g depart_clock) hn)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ ht ↦ join_density h g n ht

theorem disk_triangle (hn : ContinuousOn n (disk b)) (hx : x ∈ disk b)
    (hy : y ∈ disk b) (hz : z ∈ disk b) :
    distance b x z n ≤ distance b x y n + distance b y z n := by
  rw [← sub_le_iff_le_add]
  refine le_csInf ?_ ?_
  · exact ⟨_,_,disk_chord hx hy,rfl⟩
  rintro a ⟨γ,hγ,rfl⟩
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  refine le_csInf ?_ ?_
  · exact ⟨_,_,disk_chord hy hz,rfl⟩
  rintro a ⟨η,hη,rfl⟩
  rw [sub_le_iff_le_add,add_comm,← join_length hγ hη hn]
  exact competitor (join_path hγ hη) n

#print axioms join_speed
#print axioms join_density
#print axioms join_length
#print axioms disk_triangle
end Helmholtz.Simple.Rigidity
end
