import FinishB4Escape

/-! No unnoticed long shot can appear when the local inverse theorem
is applied. A sufficiently long launch would already have left the
disk containing both endpoints, contradicting the chord property. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing.Disk
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms Helmholtz.Convexity
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512

variable {c R T : ℝ} {a : Base c} {x y : Plane} {hp : LinearPeano}
  {p : Endpoints (Base c)}

theorem Depart.exits (h : Depart hp R T p) {v : Plane} (hv : v ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ u ≤ T / ‖v‖ ∧
      bound R p < ‖(orbit hp p.1 p.2.1 v u).1‖ := by
  have hv' := norm_pos_iff.mpr hv
  have hd : ‖v‖⁻¹ • v ∈ sphere (0:Plane) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv'),
      inv_mul_cancel₀ hv'.ne']
  obtain ⟨t,ht,hT,he⟩ := h _ hd
  rw [smul_smul,← div_eq_mul_inv,scaled] at he
  exact ⟨t/‖v‖,div_pos ht hv',div_le_div_of_nonneg_right hT hv'.le,he⟩

theorem Depart.velocity (h : Depart hp R T p) (hT : 0 < T) (hR : 1 ≤ R)
    (w : Plane) (hw : Shot (exponential (orbit hp)) p w) : ‖w‖ ≤ T := by
  by_contra! hgt
  have hw' := hT.trans hgt
  obtain ⟨t,ht,hb,he⟩ := h.exits (norm_pos_iff.mp hw')
  have hx : ‖p.2.1‖ ≤ bound R p := (le_max_left _ _).trans (le_max_right _ _)
  have hy : ‖(orbit hp p.1 p.2.1 w 1).1‖ ≤ bound R p := by
    change (orbit hp p.1 p.2.1 w 1).1 = p.2.2 at hw
    rw [hw]
    exact (le_max_right _ _).trans (le_max_right _ _)
  exact he.not_ge (geodesic_chord_inside (info p.1).1 (hR.trans (le_max_left _ _))
    (solves hp p.1 p.2.1 w) hx hy t ⟨ht.le,hb.trans (div_le_one_of_le₀ hgt.le hw'.le)⟩)

theorem core_shot (hp : LinearPeano) (h : SimpleDisc (read a) R)
    (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R) :
    UniqueShot (exponential (orbit hp)) (a,x,y) := by
  obtain ⟨flow,E,hF,_,hu,hd⟩ := h.2.2 x hx
  have he : exponential (orbit hp) a x = E := by
    funext v
    rw [exponential,← unique hp a (hF v).1]
    exact (hF v).2.2.symm
  obtain ⟨v,hv,huniq⟩ := hu y hy
  refine ⟨v,?_,?_,?_⟩
  · change exponential (orbit hp) a x v = y
    rw [he,hv.1]
  · change DifferentiableAt ℝ (exponential (orbit hp) a x) v ∧
      Function.Bijective (fderiv ℝ (exponential (orbit hp) a x) v)
    rw [he]
    exact hd v hv.2
  intro w hw
  change exponential (orbit hp) a x w = y at hw
  rw [he] at hw
  apply huniq w
  refine ⟨hw,geodesic_chord_inside h.2.1 h.1 (hF w).1 (mem_closedBall_zero_iff.mp hx) ?_⟩
  rw [← (hF w).2.2,hw]
  exact mem_closedBall_zero_iff.mp hy

def Works (hp : LinearPeano) (R : ℝ) (p : Endpoints (Base c)) :=
  UniqueShot (exponential (orbit hp)) p ∧
    ∀ v : Plane, v ≠ 0 → ∃ t : ℝ, 0 < t ∧ R < ‖(orbit hp p.1 p.2.1 v t).1‖

theorem near (hp : LinearPeano) (hc : 0 < c) (h : SimpleDisc (read a) R)
    (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R) :
    ∀ᶠ p in 𝓝 (a,x,y), Works hp R p := by
  have hu := core_shot hp h hx hy
  obtain ⟨T,hT,ht⟩ := local_escape hp hc h hx hy
  have hl : ∀ v, Shot (exponential (orbit hp)) (a,x,y) v →
      LocalShot (exponential (orbit hp)) (a,x,y) v := by
    intro v hv
    obtain ⟨w,_,hw,he⟩ := hu
    refine local_shot_of_derivative (shot_cont hp hc)
      (fun b z u => (exponential_deriv hp hc b z u).differentiableAt)
      (shot_deriv_cont hp hc) hv ?_
    rw [he v hv]
    exact hw
  have hs := stable_shot (R:=T) (shot_cont hp hc) hu hl
    (ht.mono fun _ hnear => hnear.velocity hT h.1)
  filter_upwards [hs,ht] with p huni hnear
  refine ⟨huni,?_⟩
  intro v hv
  obtain ⟨u,h₁,_,h₂⟩ := hnear.exits hv
  exact ⟨u,h₁,(le_max_left _ _).trans_lt h₂⟩

#print axioms near
end Helmholtz.Simple.Diff.Smoothing.Disk
end
