import Helmholtz.P1S5PolarRegular
import Helmholtz.P1S5PolarCut

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
Uniform localized kernel bounds from the distance, Jacobi and weight
Taylor coefficients. The source and observation radii may approach one.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Helmholtz.Data Helmholtz.P1S5Kernel Filter
open scoped Topology
set_option maxHeartbeats 1300000

variable {s c B C : ℝ}

theorem Bounded.mono {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : Bounded B f x) (h : B ≤ C) : Bounded C f x :=
  ⟨hf.1,fun i hi => (hf.2 i hi).trans h⟩

theorem Bounded.congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (hf : Bounded B f x) (he : g =ᶠ[𝓝 x] f) : Bounded B g x := by
  refine ⟨hf.1.congr_of_eventuallyEq he,?_⟩
  intro i hi
  rw [(he.iteratedFDeriv i (𝕜:=ℝ)).eq_of_nhds]
  exact hf.2 i hi

def Coeffs.OnDisk (g : Coeffs) (s c B : ℝ) : Prop :=
  ∀ p : Joint, p.1 ≠ p.2 → ‖p.1‖ ≤ s → ‖p.2‖ ≤ s → g.Good c B (coords p)

theorem expansion_profile (hs : 1 < s) (hc : 0 < c) (B : ℝ) :
    ∃ M : ℝ, ∀ g : Coeffs, g.OnDisk s c B → Profile M (2*s) (g.localized hs) := by
  obtain ⟨L,hL,hl⟩ := reduced_bound (2*s) B hc
  obtain ⟨P,hP,hp⟩ := compact_bound (domain_compact (2*s))
    (fun _ _ => (window_smooth hs).contDiffAt)
  obtain ⟨Z,hZ,hz⟩ := compact_bound (domain_compact (2*s))
    (fun _ _ => contDiffAt_const (c:=(0:ℝ)))
  refine ⟨Z+4*P*L,fun g hg => ⟨?_,g.localized_away hs⟩⟩
  intro p he hx hr
  have hu := coords_mem he hx hr
  by_cases h : s < ‖p.1‖ ∨ s < ‖p.2‖
  · exact ((hz _ hu).congr (g.localized_out hs he h)).mono
      (le_add_of_nonneg_right (by positivity))
  push Not at h
  exact ((hp _ hu).mul (hl g _ hu (hg p he h.1 h.2))).mono (le_add_of_nonneg_left hZ)

theorem expansion_regular (hs : 1 < s) (hc : 0 < c) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Coeffs, g.OnDisk s c B →
      Regular C (2*s) (Function.curry (kernel (g.localized hs))) := by
  obtain ⟨M,hm⟩ := expansion_profile hs hc B
  obtain ⟨C,hc',hu⟩ := profile_regular M (by linarith : 0 ≤ 2*s)
  exact ⟨C,hc',fun g hg => hu _ (hm g hg)⟩

#print axioms Bounded.mono
#print axioms Bounded.congr
#print axioms expansion_profile
#print axioms expansion_regular
end Helmholtz.P1S5Polar
end
