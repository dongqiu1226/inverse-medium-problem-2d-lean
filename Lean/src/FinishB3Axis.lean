import FinishB3Circle

/-! Actual optical axis and mixed-variable distance on the full
cylinder. No continuous global argument of a unit vector is used. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior (uniform_positive)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Incoming.Boundary Incoming.Boundary.Flow
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024

variable {S : Set Medium} {R D b ε : ℝ} {hs : SimpleFamily S}
  {n : ℕ} {β : ℝ}

theorem Geometry.positive (h : Geometry hs R) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ i : S, ∀ x, c ≤ i.val.n x := by
  obtain ⟨c,hc,hu,hf⟩ := uniform_positive hs h.inhabited
  exact ⟨c,hc,hu,fun i => by simpa only [in_family] using hf (index hs i)⟩

def optical (b : ℝ) (n : Medium) (p : Site) := distance n p.1 (boundaryPoint b p.2)

theorem Geometry.site (h : Geometry hs R) (hp : 0 < b) (hd : D < b) (hr : b < R)
    (hm : MetricJets S (n+2) β) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets (n+2) β (cylinder D) (fun i : S => optical b i.val) ∧
    ∃ c, 0 < c ∧ ∀ i : S, ∀ p ∈ cylinder D, c ≤ optical b i.val p := by
  obtain ⟨r,h₁,h₂⟩ := exists_between hr
  have hv := site_jets (n:=n+2) (ι:=↥S) D hp hb hu
  have he := (h.energy_jets h₂ hm hb hu).compose (cylinder_open D) hb hv
    (hv.lip (cylinder_convex D)) (fun _ => site_maps hp hd h₁)
  obtain ⟨c,hc,_,hn⟩ := h.positive
  have hgap := sub_pos.mpr hd
  have lower (i : S) (p : Site) (hP : p ∈ cylinder D) :
      Real.sqrt c * (b-D) ≤ optical b i.val p := by
    have ha := site_maps hp hd hr hP
    rw [← openPairs_eq] at ha
    exact (mul_le_mul_of_nonneg_left (gap hp hP) (Real.sqrt_nonneg _)).trans
      (lower_length (valid (h.disk i).simple ha) hc (hn i))
  refine ⟨?_,_,by positivity,lower⟩
  have hm' (i : S) (p : Site) (hP : p ∈ cylinder D) :
      (Real.sqrt c * (b-D))^2 ≤ energy i.val p.1 (boundaryPoint b p.2) := by
    rw [← distance_sq]
    exact pow_le_pow_left₀ (by positivity) (lower i p hP) _
  have ha := he.separated (g:=Real.sqrt) (cylinder_open D)
    (isClosed_Ici (a:=(Real.sqrt c*(b-D))^2)) (fun i p hP => hm' i p hP)
    (fun y hy => contDiffAt_id.sqrt (ne_of_gt
      (lt_of_lt_of_le (by positivity : 0 < (Real.sqrt c * (b-D))^2) hy)))
  exact ha.congr fun i p hP => by
    filter_upwards [(cylinder_open D).mem_nhds hP] with q hq
    change distance _ _ _ = Real.sqrt (energy i.val q.1 (boundaryPoint b q.2))
    rw [← distance_sq]
    exact (Real.sqrt_sq ((show 0 < Real.sqrt c*(b-D) by positivity).le.trans
      (lower i q hq))).symm

theorem Geometry.axes (h : Geometry hs R) (hp : 0 < b) (hd : D < b) (hr : b < R)
    (hm : MetricJets S (n+2) β) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets (n+1) β (cylinder D) (fun i : S => fun p => axis i.val p.1 (boundaryPoint b p.2)) := by
  obtain ⟨r,h₁,h₂⟩ := exists_between hr
  have hv := site_jets (n:=n+1) (ι:=↥S) D hp hb hu
  have ha := (h.launch h₂ hm hb hu).compose (cylinder_open D) hb hv
    (hv.lip (cylinder_convex D)) (fun _ => site_maps hp hd h₁)
  obtain ⟨ht,c,hc,hl⟩ := h.site hp hd hr hm hb hu
  have hi := ht.down.separated (g:=fun t : ℝ => t⁻¹) (cylinder_open D)
    (isClosed_Ici (a:=c)) (fun i p hP => hl i p hP)
    (fun _ hy => contDiffAt_id.inv (ne_of_gt (hc.trans_le hy)))
  exact hi.bilinear (cylinder_open D) ha (ContinuousLinearMap.lsmul ℝ ℝ)

theorem axis_four (hs : SimpleFamily S) (hne : S.Nonempty)
    (hdisk : ∀ a, SimpleDisc (Helmholtz.P1S5Prior.media hs a) R)
    (hm : SmoothBound S ε) (hp : 0 < b) (hd : D < b) (hr : b < R) :
    Jets 4 0 (Incoming.Boundary.interior D)
      (fun i : S => fun p => axis i.val p.1 (boundaryPoint b p.2)) := by
  rw [← cylinder_eq]
  exact (Geometry.axes (n:=3) ⟨hne,hdisk⟩ hp hd hr (fifth hm) le_rfl zero_le_one)

#print axioms axis_four
end Helmholtz.Simple.Upper.Uniform
end
