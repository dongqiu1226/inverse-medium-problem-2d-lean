import Helmholtz.P1S5PolarFamily
import Helmholtz.P1S5HalfUpper

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Keep a plateau covering the whole enlarged testing disk. Incorporate
the reciprocal left weight in the polar profile before applying the
joint derivative estimates.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Helmholtz.Data Helmholtz.P1S5Symbol Helmholtz.P1S5Gain Filter Metric
open scoped Topology
set_option maxHeartbeats 1200000

variable {s r c B : ℝ} {n : Medium}

def plateau (hr : 1 < r) (hs : r < s) : ContDiffBump (0:Plane) :=
  ⟨r,s,zero_lt_one.trans hr,hs⟩

def side (hr : 1 < r) (hs : r < s) (n : Medium) (p : Polar) :=
  plateau hr hs p.1 * plateau hr hs (endpoint p) * (-(fourth n p.1)/2)

def sideKernel (hr : 1 < r) (hs : r < s) (n : Medium) (g : Coeffs) (p : Polar) :=
  side hr hs n p * g.reduced p

theorem side_smooth (hr : 1 < r) (hs : r < s) (hn : ContDiff ℝ 4 n.n) :
    ContDiff ℝ 2 (side hr hs n) := by
  have h : ContDiff ℝ 2 (fourth n) := (fourth_smooth hn).of_le (by norm_num)
  exact (((plateau hr hs).contDiff.comp contDiff_fst).mul
    ((plateau hr hs).contDiff.comp endpoint_smooth)).mul ((h.comp contDiff_fst).neg.div_const _)

theorem side_one (hr : 1 < r) (hs : r < s) (n : Medium) {p : Joint} (hp : p.1 ≠ p.2)
    (hx : ‖p.1‖ ≤ r) (hy : ‖p.2‖ ≤ r) :
    side hr hs n (coords p) = -(fourth n p.1)/2 := by
  have he (x : Plane) (h : ‖x‖ ≤ r) : plateau hr hs x = 1 :=
    (plateau hr hs).one_of_mem_closedBall (by simpa [plateau,mem_closedBall] using h)
  rw [side,endpoint_coords p hp,he _ hy,show plateau hr hs (coords p).1 = 1 from he _ hx,
    one_mul,one_mul]
  rfl

theorem side_out (hr : 1 < r) (hs : r < s) (n : Medium) (g : Coeffs) {p : Joint}
    (hp : p.1 ≠ p.2) (h : s < ‖p.1‖ ∨ s < ‖p.2‖) :
    sideKernel hr hs n g =ᶠ[𝓝 (coords p)] fun _ => 0 := by
  have he (x : Plane) (hx : s < ‖x‖) : plateau hr hs x = 0 :=
    (plateau hr hs).zero_of_le_dist (by simpa [plateau] using hx.le)
  rcases h with h|h
  · have hx : s < ‖(coords p).1‖ := h
    filter_upwards [continuous_fst.norm.continuousAt.eventually (lt_mem_nhds hx)] with a ha
    simp [sideKernel,side,he _ ha]
  have hy : s < ‖endpoint (coords p)‖ := by rwa [endpoint_coords p hp]
  filter_upwards [endpoint_smooth.continuous.norm.continuousAt.eventually (lt_mem_nhds hy)] with a ha
  simp [sideKernel,side,he _ ha]

theorem side_profile (hr : 1 < r) (hs : r < s) (hn : ContDiff ℝ 4 n.n)
    (hc : 0 < c) {g : Coeffs} (hg : g.OnDisk s c B) :
    ∃ M : ℝ, Profile M (2*s) (sideKernel hr hs n g) := by
  obtain ⟨L,hL,hl⟩ := reduced_bound (2*s) B hc
  obtain ⟨P,hP,hp⟩ := compact_bound (domain_compact (2*s))
    (fun _ _ => (side_smooth hr hs hn).contDiffAt)
  obtain ⟨Z,hZ,hz⟩ := compact_bound (domain_compact (2*s))
    (fun _ _ => contDiffAt_const (c:=(0:ℝ)))
  refine ⟨Z+4*P*L,?_,?_⟩
  · intro p he hx hd
    have hu := coords_mem he hx hd
    by_cases h : s < ‖p.1‖ ∨ s < ‖p.2‖
    · exact ((hz _ hu).congr (side_out hr hs n g he h)).mono
        (le_add_of_nonneg_right (by positivity))
    push Not at h
    exact ((hp _ hu).mul (hl g _ hu (hg p he h.1 h.2))).mono (le_add_of_nonneg_left hZ)
  intro p h
  by_cases he : p.1 = p.2
  · exact kernel_diag he
  have h' : s < ‖p.1‖ ∨ s < ‖p.2‖ := by
    by_contra! hz
    unfold radius at h
    rcases h with h|h <;> linarith [norm_sub_le p.2 p.1]
  rw [kernel,(side_out hr hs n g he h').eq_of_nhds,mul_zero]

theorem side_regular (hr : 1 < r) (hs : r < s) (hn : ContDiff ℝ 4 n.n)
    (hc : 0 < c) {g : Coeffs} (hg : g.OnDisk s c B) :
    ∃ C : ℝ, P1S5Kernel.Regular C (2*s) (Function.curry (kernel (sideKernel hr hs n g))) ∧
      Estimates C (kernel (sideKernel hr hs n g)) := by
  obtain ⟨M,hm⟩ := side_profile hr hs hn hc hg
  obtain ⟨C,hC,h⟩ := profile_estimates M (2*s)
  exact ⟨C,(h _ hm).regular hC hm (by linarith),h _ hm⟩

#print axioms side_smooth
#print axioms side_one
#print axioms side_out
#print axioms side_profile
#print axioms side_regular
end Helmholtz.P1S5Polar
end
