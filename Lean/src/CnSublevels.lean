import CnCrossing

/-!
Appendix A. A signed defining function for the bounded side of a
moving simple closed curve. No temporal inclusion property, preferred
orientation or containment in the initial disk is assumed. Smoothness
is used only near the trace. Global continuity is enough elsewhere.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

abbrev Levels := ℝ → Fn

def slice (φ : Levels) (t : ℝ) : Set Plane := {x | φ t x ≤ 0}
def unpack (φ : Levels) (z : ℝ × Plane) := φ z.1 z.2
def spatialPart (φ : Levels) (t : ℝ) (x v : Plane) :=
  fderiv ℝ (unpack φ) (t,x) (0,v)
def temporalPart (φ : Levels) (t : ℝ) (x : Plane) :=
  fderiv ℝ (unpack φ) (t,x) (1,0)

/-- Generic geometric input from the signed collar of a smoothly
varying Jordan curve. It does not refer to any evolution equation. -/
structure Defining (I : Set ℝ) (Y : Family) (φ : Levels) : Prop where
  compact : ∀ t ∈ I, IsCompact (slice φ t)
  time : ∀ x, ContinuousOn (fun s => φ s x) I
  space : ∀ t ∈ I, Continuous (φ t)
  trace : ∀ t ∈ I, ∀ x, φ t x = 0 ↔ x ∈ Set.range (Y t)
  regular : ∀ t ∈ I, ∀ u, DifferentiableAt ℝ (unpack φ) (t,Y t u)
  derivative : ∀ t ∈ I, ∀ u, ContinuousAt (fderiv ℝ (unpack φ)) (t,Y t u)
  transverse : ∀ t ∈ I, ∀ u, ∃ v, spatialPart φ t (Y t u) v ≠ 0

variable {I : Set ℝ} {Y : Family} {φ : Levels} {t : ℝ} {x : Plane}

theorem space_derivative (hf : DifferentiableAt ℝ (unpack φ) (t,x)) (v : Plane) :
    HasDerivAt (fun s : ℝ => φ t (x+s • v)) (spatialPart φ t x v) 0 := by
  have h₀ : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h₁ := (hasDerivAt_const (0:ℝ) t).prodMk h₀
  have hd : DifferentiableAt ℝ (unpack φ) (t,x+(0:ℝ) • v) := by simpa using hf
  simpa only [Function.comp_def,unpack,spatialPart,zero_smul,add_zero] using
    hd.hasFDerivAt.comp_hasDerivAt 0 h₁

theorem time_derivative (hf : DifferentiableAt ℝ (unpack φ) (t,x)) :
    HasDerivAt (fun s => φ s x) (temporalPart φ t x) t := by
  have h := hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  exact h

theorem Defining.spatial_positive (h : Defining I Y φ)
    (ht : t ∈ I) (hx : φ t x = 0) : ∃ v, 0 < spatialPart φ t x v := by
  obtain ⟨u,rfl⟩ := (h.trace t ht x).mp hx
  obtain ⟨v,hv⟩ := h.transverse t ht u
  rcases lt_or_gt_of_ne hv with hl | hl
  · refine ⟨-v,?_⟩
    have he : ((0:ℝ),-v) = -((0:ℝ),v) := by simp
    unfold spatialPart at *
    rw [he,map_neg]
    exact neg_pos.mpr hl
  · exact ⟨v,hl⟩

theorem Defining.two_sides (h : Defining I Y φ)
    (ht : t ∈ I) (hx : φ t x = 0) :
    (∃ y, φ t y < 0) ∧ x ∉ interior (slice φ t) := by
  obtain ⟨v,hv⟩ := h.spatial_positive ht hx
  have hf : DifferentiableAt ℝ (unpack φ) (t,x) := by
    obtain ⟨u,hu⟩ := (h.trace t ht x).mp hx
    rw [← hu]
    exact h.regular t ht u
  let g := fun s : ℝ => φ t (x+s • v)
  have hz : g 0 = 0 := by simpa [g] using hx
  have hd := space_derivative hf v
  obtain ⟨s,_,hs⟩ := before_contact hd hv hz (show (-1:ℝ) < 0 by norm_num)
  refine ⟨⟨_,hs⟩,?_⟩
  intro hi
  have hc : Continuous (fun s : ℝ => x+s • v) := by fun_prop
  have hm : x+(0:ℝ) • v ∈ interior (slice φ t) := by simpa using hi
  have he : ∀ᶠ s in 𝓝 (0:ℝ), x+s • v ∈ interior (slice φ t) :=
    hc.continuousAt.eventually (isOpen_interior.mem_nhds hm)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨s,hs,hp⟩ := after_contact hd hv hz hr
  have hb : s ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hs.1]
    exact hs.2
  exact hp.not_ge (show x + s • v ∈ slice φ t from interior_subset (hr' hb))

theorem Defining.interior_iff (h : Defining I Y φ) (ht : t ∈ I) :
    x ∈ interior (slice φ t) ↔ φ t x < 0 := by
  constructor
  · intro hx
    have hu : φ t x ≤ 0 := show x ∈ slice φ t from interior_subset hx
    exact hu.lt_of_ne (fun he => (h.two_sides ht he).2 hx)
  · intro hx
    have ho : IsOpen {x | φ t x < 0} := isOpen_lt (h.space t ht) continuous_const
    exact interior_maximal (show {x | φ t x < 0} ⊆ slice φ t from fun y h => le_of_lt (show φ t y < 0 from h)) ho hx

theorem Defining.boundary (h : Defining I Y φ) (ht : t ∈ I) :
    slice φ t \ interior (slice φ t) = Set.range (Y t) := by
  ext x
  rw [← h.trace t ht x,Set.mem_diff,h.interior_iff ht]
  change φ t x ≤ 0 ∧ ¬ φ t x < 0 ↔ _
  exact ⟨fun hu => le_antisymm hu.1 (not_lt.mp hu.2),fun he =>
    ⟨he.le,not_lt.mpr he.ge⟩⟩

/-- A compact planar domain lies in every closed ball containing its
boundary. The claim does not require regularity of that boundary. -/
theorem ball_of_boundary {D : Set Plane} (hd : IsCompact D)
    {p : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ x ∈ D \ interior D, ‖x-p‖ ≤ r) (z : Plane) (hz : z ∈ D) : ‖z-p‖ ≤ r := by
  obtain ⟨x,hx,hmax⟩ := hd.exists_isMaxOn ⟨z,hz⟩ (norm_sub_cont p).continuousOn
  have hle : ‖z-p‖ ≤ ‖x-p‖ := hmax hz
  refine hle.trans ?_
  by_contra! hxr
  have hi : x ∈ interior D := by
    by_contra he
    exact hxr.not_ge (hb x ⟨hx,he⟩)
  let Y := fun t : ℝ => x+t • (x-p)
  have hc : Continuous Y := by unfold Y; fun_prop
  have h₀ : Y 0 ∈ interior D := by simpa [Y] using hi
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), Y t ∈ interior D :=
    hc.continuousAt.continuousWithinAt.eventually (isOpen_interior.mem_nhds h₀)
  obtain ⟨t,ht,hpos⟩ := (hu.and (self_mem_nhdsWithin :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi (0:ℝ))).exists
  have hp : 0 < t := hpos
  have hm : ‖Y t-p‖ ≤ ‖x-p‖ := hmax (interior_subset ht)
  have he : Y t - p = (1+t) • (x-p) := by unfold Y; rw [add_smul,one_smul]; abel
  rw [he,norm_smul, Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1+t)] at hm
  nlinarith [mul_pos hp (hr.trans_lt hxr)]

theorem Defining.radius (h : Defining I Y φ) (ht : t ∈ I)
    {p : Plane} {r : ℝ} (hr : 0 ≤ r) (hb : ∀ u, ‖Y t u - p‖ ≤ r)
    (x : Plane) (hx : x ∈ slice φ t) : ‖x-p‖ ≤ r := by
  refine ball_of_boundary (h.compact t ht) hr ?_ x hx
  rw [h.boundary ht]
  rintro _ ⟨u,rfl⟩
  exact hb u

#print axioms space_derivative
#print axioms time_derivative
#print axioms Defining.spatial_positive
#print axioms Defining.two_sides
#print axioms Defining.interior_iff
#print axioms Defining.boundary
#print axioms ball_of_boundary
#print axioms Defining.radius

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
