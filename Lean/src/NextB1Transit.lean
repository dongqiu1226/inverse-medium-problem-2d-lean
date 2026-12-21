import NextB1Tube

/-! Match the endpoints of one actual flight to a minimizing
affine segment. Simplicity identifies the entire orbit, including
its continuation past exit. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (solution components)
open Helmholtz.Simple.OpticalComparison (Allowed Minimizing travel speed Joint)
open scoped Topology Real ContDiff

set_option maxHeartbeats 2100000
variable {b t T : ℝ} {n : Medium} {γ : OpticalComparison.Rays}
  {q z : ArcPair}

def Hits (b : ℝ) (n : Medium) (q z : ArcPair) :=
  OpticalComparison.point b z.1 = b • radial (q.1/b) ∧
  OpticalComparison.point b z.2 = (actualFlow b n q (actualExit b n q)).1

theorem Tube.same (h : Tube b n γ) (hs : SimpleDisc n b)
    (hq : q ∈ incomingWindow b) (hz : Hits b n q z) :
    γ z.1 z.2 = normalized b n q.1 q.2 ∧ L γ z = actualExit b n q := by
  have hf : flight n b q := all_flights h.radius hs q.1 hq.2
  obtain ⟨w,Z,hw,he⟩ := h.orbit z.1 z.2
  have h₁ := (h.minimizer z.1 z.2).1.2.2.1
  rw [he] at h₁
  have h₂ := scale_orbit hf.start (actualExit b n q)
  rw [← hz.1] at h₂
  have he' := match_orbits hs (boundary_radius h.radius z.1).le
    ((congrArg norm h₁).trans (boundary_radius h.radius z.2)).le
    (show (Z 1).1 = (rescaleOrbit (actualExit b n q) (actualFlow b n q) 1).1 by
      dsimp only at h₁
      rw [h₁,hz.2,rescaleOrbit,mul_one]) hw h₂
  have hpath : γ z.1 z.2 = normalized b n q.1 q.2 := by rw [he,he']; rfl
  refine ⟨hpath,?_⟩
  have hv := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    ((entry_laws h.radius hq).2.1.trans (one_pow 2).symm)
  rw [L,V,hpath,(hf.path 0).deriv,mul_zero,hf.start.1,norm_smul,
    Real.norm_of_nonneg hf.positive.le,hv,mul_one]

theorem Tube.transit (h : Tube b n γ) (hs : SimpleDisc n b)
    (hq : q ∈ incomingWindow b) (hz : Hits b n q z) (ht : 0 ≤ t) :
    let x := (actualFlow b n q t).1
    (t ≤ actualExit b n q ∧ ‖x‖ < 1 →
      h.cylinder.P (z,t) = x ∧ h.cylinder.W (z,t) = (n.n x)⁻¹) ∧
    (actualExit b n q < t ∨ 1 ≤ ‖x‖ → h.cylinder.silent (z,t)) := by
  obtain ⟨hp,hl⟩ := h.same hs hq hz
  have hpos : 0 < actualExit b n q :=
    (show flight n b q from all_flights h.radius hs q.1 hq.2).positive
  have he : γ z.1 z.2 (t / actualExit b n q) = (actualFlow b n q t).1 := by
    rw [hp,normalized,mul_div_cancel₀ _ hpos.ne']
  dsimp only
  rcases lt_or_ge (L γ z) (b-1) with he'|he'
  · have hx := h.short he' (div_nonneg ht hpos.le)
    rw [he] at hx
    exact ⟨fun ha => (ha.2.not_ge hx).elim,fun _ => h.quiet he' ht⟩
  have hm : h.cylinder.P (z,t) = (actualFlow b n q t).1 := by
    change γ z.1 z.2 (t / clock h.radius γ z) = _
    rw [clock_exact h.radius he',hl,he]
  refine ⟨fun _ => ⟨hm,?_⟩,?_⟩
  · change (n.n (h.cylinder.P (z,t)))⁻¹ = _
    rw [hm]
  rintro (ht'|hx)
  · exact h.after (hl.trans_lt ht')
  left
  rw [hm]
  exact hx

#print axioms Tube.transit
end Helmholtz.Simple.Upper.Incoming.Boundary
end
