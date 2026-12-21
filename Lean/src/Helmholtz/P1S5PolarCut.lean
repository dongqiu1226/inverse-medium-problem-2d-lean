import Helmholtz.P1S5Expansion
import Helmholtz.P1S5ProfileBounds

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
A single cutoff on each endpoint is one on the data disk. The
expansion need only be controlled on a slightly larger disk.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Helmholtz.Data Filter Metric
open scoped Topology
set_option maxHeartbeats 1300000

variable {s c B : ℝ}

def disk (hs : 1 < s) : ContDiffBump (0 : Plane) := ⟨1,s,by norm_num,hs⟩

def endpoint (p : Polar) := p.1 + p.2.1 • p.2.2

def window (hs : 1 < s) (p : Polar) := disk hs p.1 * disk hs (endpoint p)

def Coeffs.localized (g : Coeffs) (hs : 1 < s) (p : Polar) := window hs p * g.reduced p

theorem endpoint_coords (p : Joint) (hp : p.1 ≠ p.2) : endpoint (coords p) = p.2 := by
  change p.1 + radius p • ((radius p)⁻¹ • (p.2-p.1)) = _
  rw [smul_inv_smul₀ (radius_pos hp).ne']
  abel

theorem endpoint_smooth : ContDiff ℝ 2 endpoint := by unfold endpoint; fun_prop

theorem window_smooth (hs : 1 < s) : ContDiff ℝ 2 (window hs) :=
  (((disk hs).contDiff).comp contDiff_fst).mul (((disk hs).contDiff).comp endpoint_smooth)

theorem window_one (hs : 1 < s) {p : Joint} (hp : p.1 ≠ p.2)
    (hx : ‖p.1‖ ≤ 1) (hy : ‖p.2‖ ≤ 1) : window hs (coords p) = 1 := by
  rw [window,endpoint_coords p hp]
  have h (x : Plane) (hx : ‖x‖ ≤ 1) : disk hs x = 1 :=
    (disk hs).one_of_mem_closedBall (by simpa [disk,mem_closedBall] using hx)
  exact (congrArg₂ (· * ·) (h _ hx) (h _ hy)).trans (one_mul _)

theorem Coeffs.localized_zero (g : Coeffs) (hs : 1 < s) (p : Polar)
    (hp : s < ‖p.1‖ ∨ s < ‖endpoint p‖) : g.localized hs p = 0 := by
  have h (x : Plane) (hx : s < ‖x‖) : disk hs x = 0 :=
    (disk hs).zero_of_le_dist (by simpa [disk] using hx.le)
  rcases hp with hp|hp
  · simp [localized,window,h _ hp]
  simp [localized,window,h _ hp]

theorem Coeffs.localized_out (g : Coeffs) (hs : 1 < s) {p : Joint}
    (hp : p.1 ≠ p.2) (h : s < ‖p.1‖ ∨ s < ‖p.2‖) :
    g.localized hs =ᶠ[𝓝 (coords p)] fun _ => 0 := by
  rcases h with h|h
  · have hx : s < ‖(coords p).1‖ := h
    filter_upwards [continuous_fst.norm.continuousAt.eventually (lt_mem_nhds hx)] with a ha
    exact g.localized_zero hs a (.inl ha)
  have hy : s < ‖endpoint (coords p)‖ := by rwa [endpoint_coords p hp]
  filter_upwards [endpoint_smooth.continuous.norm.continuousAt.eventually (lt_mem_nhds hy)] with a ha
  exact g.localized_zero hs a (.inr ha)

theorem Coeffs.localized_away (g : Coeffs) (hs : 1 < s) (p : Joint)
    (hp : 2*s < ‖p.1‖ ∨ 2*s < radius p) : kernel (g.localized hs) p = 0 := by
  by_cases he : p.1 = p.2
  · exact kernel_diag he
  have h : s < ‖p.1‖ ∨ s < ‖p.2‖ := by
    by_contra! hz
    unfold radius at hp
    rcases hp with h|h <;> linarith [norm_sub_le p.2 p.1]
  rw [kernel,(g.localized_out hs he h).eq_of_nhds,mul_zero]

#print axioms endpoint_coords
#print axioms endpoint_smooth
#print axioms window_smooth
#print axioms window_one
#print axioms Coeffs.localized_zero
#print axioms Coeffs.localized_out
#print axioms Coeffs.localized_away
end Helmholtz.P1S5Polar
end
