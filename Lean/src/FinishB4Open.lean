import FinishB4Chords

/-! The C² openness used for the smooth approximation, for varying
two-point rays, and for the small ball around the flat coefficient.
Only the same linear-growth Peano theorem as in §2 remains. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms Helmholtz.Convexity
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512

namespace Disk
variable {c R : ℝ} {a : Base c}

theorem of_works (hp : LinearPeano) (hR : 1 ≤ R)
    (h : ∀ x ∈ closedBall 0 R, ∀ y ∈ closedBall 0 R, Works hp R (a,x,y)) :
    SimpleDisc (read a) R := by
  refine ⟨hR,(info a).1,?_⟩
  intro x hx
  have hu (y : Plane) (hy : y ∈ closedBall 0 R) :
      UniqueShot (exponential (orbit hp)) (a,x,y) := (h x hx y hy).1
  refine ⟨orbit hp a x,exponential (orbit hp) a x,
    fun v => ⟨solves hp a x v,fun _ hz => unique hp a hz,rfl⟩,(h x hx x hx).2,?_,?_⟩
  · intro y hy
    obtain ⟨v,hv,_,huniq⟩ := hu y hy
    refine ⟨v,⟨hv,geodesic_chord_inside (info a).1 hR (solves hp a x v)
      (mem_closedBall_zero_iff.mp hx) ?_⟩,fun w hw => huniq w hw.1⟩
    change (orbit hp a x v 1).1 = y at hv
    rw [hv]
    exact mem_closedBall_zero_iff.mp hy
  intro v hv
  obtain ⟨w,_,hreg,huniq⟩ := hu (exponential (orbit hp) a x v)
    (mem_closedBall_zero_iff.mpr (hv 1 ⟨zero_le_one,le_rfl⟩))
  rw [huniq v rfl]
  exact hreg

theorem nearby (hp : LinearPeano) (hc : 0 < c) (h : SimpleDisc (read a) R) :
    ∀ᶠ b in 𝓝 a, SimpleDisc (read b) R := by
  let K := closedBall (0:Plane) R ×ˢ closedBall (0:Plane) R
  let V := interior {p : Endpoints (Base c) | Works hp R p}
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hsub : ({a} : Set (Base c)) ×ˢ K ⊆ V := by
    rintro ⟨b,x,y⟩ ⟨hb,hx,hy⟩
    change b = a at hb
    subst b
    exact mem_interior_iff_mem_nhds.mpr (near hp hc h hx hy)
  obtain ⟨P,U,hP,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton hK
    isOpen_interior hsub
  filter_upwards [hP.mem_nhds (h₁ (mem_singleton a))] with b hb
  exact of_works hp h.1 (fun x hx y hy =>
    interior_subset (s:={p : Endpoints (Base c) | Works hp R p})
    (h₃ (show (b,x,y) ∈ P ×ˢ U from ⟨hb,h₂ ⟨hx,hy⟩⟩)))

end Disk

open Disk

theorem simple_open (hp : LinearPeano) : OpenDisks := by
  intro n R hn
  obtain ⟨a,_,ha,hlo,_⟩ := point_bounds n
  let c := a/2
  have hc : 0 < c := half_pos ha
  have hmin : ∀ x, c ≤ n.n x := fun x => (half_le_self ha.le).trans (hlo x)
  let u := insertMetric n hn.2.1 hmin
  have hu : SimpleDisc (read u) R := by
    rw [show read u = n from read_insert _ _ _]
    exact hn
  by_contra! hbad
  let r (i : ℕ) := min c (1/((i:ℝ)+1))
  have hr (i : ℕ) : 0 < r i := lt_min hc (by positivity)
  choose m hd he hnot using fun i => hbad (r i) (hr i)
  have hclose (i : ℕ) : Close 2 (r i) (m i).n n.n := he i
  have hpos (i : ℕ) (x : Plane) : c ≤ (m i).n x := by
    have hh := (hclose i).point x
    rw [Real.norm_eq_abs] at hh
    have hh' : r i ≤ c := min_le_left _ _
    have hct : c+c = a := add_halves _
    linarith [(abs_lt.mp hh).1,hlo x]
  have ht : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, Close 2 δ (m i).n n.n := by
    intro δ hδ
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually
      (gt_mem_nhds hδ)] with i hi
    exact (hclose i).mono le_rfl ((min_le_right _ _).trans hi.le)
  obtain ⟨i,hi⟩ := ((base_limit hd hpos hn.2.1 hmin ht).eventually (nearby hp hc hu)).exists
  rw [read_insert] at hi
  exact hnot i hi

#print axioms simple_open
end Helmholtz.Simple.Diff.Smoothing
end
