import NextB1Radius
import WFB2MetricVariation
import WFB2EscapeScale
import HourBAffine

/-! A boundary-to-boundary geodesic continued beyond its endpoint
cannot re-enter the open disk. Smooth the clock at the diagonal by
changing only lengths shorter than the free collar. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (solution components)
open Helmholtz.Simple.OpticalComparison (Allowed Minimizing travel speed Joint)
open scoped Topology Real ContDiff

set_option maxHeartbeats 1800000
variable {b t : ℝ} {x v : Plane} {n : Medium} {Z : ℝ → Plane × Plane}

theorem beyond (hb : 1 < b) (hn : ContDiff ℝ 2 n.n)
    (hz : solution n x v Z) (hx : ‖x‖ ≤ b) (hy : ‖(Z 1).1‖ = b)
    (ht : 1 < t) : b ≤ ‖(Z t).1‖ := by
  by_contra! h
  have ht₀ := zero_lt_one.trans ht
  have hseg := geodesic_chord_inside hn hb.le (scale_orbit hz t) hx
    (by simpa [rescaleOrbit] using h.le)
  have hm : IsLocalMax (fun s => inner ℝ (Z 1).1 (Z s).1) 1 := by
    filter_upwards [Ioo_mem_nhds zero_lt_one ht] with s hs
    have he := hseg (s/t) ⟨div_nonneg hs.1.le ht₀.le,(div_le_one ht₀).mpr hs.2.le⟩
    change ‖(Z (t*(s/t))).1‖ ≤ b at he
    rw [mul_div_cancel₀ _ ht₀.ne'] at he
    change inner ℝ (Z 1).1 (Z s).1 ≤ inner ℝ (Z 1).1 (Z 1).1
    rw [real_inner_self_eq_norm_sq,sq]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (he.trans_eq hy.symm) (norm_nonneg _))
  have hd : HasDerivAt (fun s => inner ℝ (Z 1).1 (Z s).1)
      (inner ℝ (Z 1).1 (Z 1).2) 1 :=
    (innerSL ℝ (Z 1).1).hasFDerivAt.comp_hasDerivAt 1 (components hz 1).1
  obtain ⟨f,hf,hf',hr⟩ :=
    tangent_free_line n (hb.trans_eq hy.symm) (hm.hasDerivAt_eq_zero hd) 1
  have heq : f = Z := phase_uniqueness hn hf' hz.2 hf
  have h' := hr t
  rw [heq,hy] at h'
  exact h.not_ge h'

variable {γ : OpticalComparison.Rays}

def V (γ : OpticalComparison.Rays) (z : ArcPair) : Plane := deriv (γ z.1 z.2) 0
def L (γ : OpticalComparison.Rays) (z : ArcPair) := ‖V γ z‖
def tube (γ : OpticalComparison.Rays) (z : ArcPair × ℝ) := γ z.1.1 z.1.2 z.2

def cap (hb : 1 < b) : ContDiffBump (0 : Plane) :=
  ⟨(b-1)/2,b-1,half_pos (sub_pos.mpr hb),half_lt_self (sub_pos.mpr hb)⟩

def clock (hb : 1 < b) (γ : OpticalComparison.Rays) (z : ArcPair) :=
  Real.sqrt (‖V γ z‖^2 + cap hb (V γ z))

theorem clock_pos (hb : 1 < b) (γ : OpticalComparison.Rays) (z : ArcPair) :
    0 < clock hb γ z := by
  apply Real.sqrt_pos.mpr
  by_cases hv : V γ z = 0
  · rw [hv,norm_zero,(cap hb).one_of_mem_closedBall (mem_closedBall_self (cap hb).rIn_pos.le)]
    norm_num
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hv)) (cap hb).nonneg

theorem clock_exact (hb : 1 < b) {z : ArcPair} (h : b-1 ≤ L γ z) :
    clock hb γ z = L γ z := by
  rw [clock,(cap hb).zero_of_le_dist (by rw [dist_zero_right]; exact h),add_zero,
    Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem clock_c1 (hb : 1 < b) (hv : ContDiff ℝ 1 (V γ)) :
    ContDiff ℝ 1 (clock hb γ) := by
  have hu : ContDiff ℝ 1 (fun z => ‖V γ z‖^2 + cap hb (V γ z)) :=
    (hv.norm_sq ℝ).add ((cap hb).contDiff.comp hv)
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (Real.contDiffAt_sqrt (Real.sqrt_pos.mp (clock_pos hb γ z)).ne').comp z hu.contDiffAt

structure Tube (b : ℝ) (n : Medium) (γ : OpticalComparison.Rays) : Prop where
  radius : 1 < b
  smooth : ContDiff ℝ 2 n.n
  minimizer : Minimizing b n γ
  orbit : BoundaryODE b n γ
  initial : ContDiff ℝ 1 (V γ)
  position : ContDiff ℝ 1 (tube γ)

theorem Tube.fixed (h : Tube b n γ) : FixedSpeed n γ :=
  fixed_speed_of_solution h.radius (h.smooth.differentiable (by norm_num)) h.orbit

theorem Tube.length (h : Tube b n γ) (z : ArcPair) : travel n γ z.1 z.2 = L γ z :=
  travel_initial h.fixed _ _

theorem Tube.past (h : Tube b n γ) (z : ArcPair) (ht : 1 < t) :
    1 ≤ ‖γ z.1 z.2 t‖ := by
  obtain ⟨w,Z,hz,he⟩ := h.orbit z.1 z.2
  have hend := (h.minimizer z.1 z.2).1.2.2.1
  rw [he] at hend ⊢
  exact h.radius.le.trans (beyond h.radius h.smooth hz (boundary_radius h.radius _).le
    ((congrArg norm hend).trans (boundary_radius h.radius z.2)) ht)

theorem Tube.short (h : Tube b n γ) {z : ArcPair} (hz : L γ z < b-1)
    (ht : 0 ≤ t) : 1 ≤ ‖γ z.1 z.2 t‖ := by
  rcases le_or_gt t 1 with ht'|ht'
  · exact short_stays_outside h.radius (h.minimizer z.1 z.2).1
      ((h.length z).trans_lt hz) t ⟨ht,ht'⟩
  exact h.past z ht'

#print axioms beyond
#print axioms clock_c1
#print axioms Tube.short
end Helmholtz.Simple.Upper.Incoming.Boundary
end
