import GeCriticalAngle

/-!
Lemma 5.6, lines 1735–1739. Classification C.
A point on the initial straight piece of a minimizing geodesic
gives the derivative of the disk infimum. No differentiability of
the minimizer as a function of the endpoints is needed here.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Critical
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Rigidity Helmholtz.Paper.WKB
open scoped Topology ContDiff Real

def flight (b : ℝ) (n : Index) (x : Plane) (s : ℝ) :=
  distance b x (boundaryPoint b s) n

def Segment (b : ℝ) (n : Index) (x : Plane) (s : ℝ) (v : Plane) :=
  ∃ d : ℝ, d ∈ Ioo 0 (b-1) ∧
    let y := boundaryPoint b s + d • v
    y ∈ disk b ∧ flight b n x s = distance b x y n + d

variable {b R s : ℝ} {n : Index} {x v : Plane}

theorem touch (hb : 1 < b) (hn : CollarMedium b n) (hx : x ∈ disk b)
    (hv : ‖v‖ = 1) (hg : Segment b n x s v) (hf : DifferentiableAt ℝ (flight b n x) s) :
    HasDerivAt (flight b n x) (-inner ℝ v (arcTangent b s)) s := by
  obtain ⟨d,hd,hy,he⟩ := hg
  have hh := zero_lt_one.trans hb
  let y := boundaryPoint b s+d • v
  let g := fun t ↦ flight b n x t-distance b x y n
  let f := fun t ↦ y-boundaryPoint b t
  have hc : g s = d := by unfold g y; rw [he,add_sub_cancel_left]
  have ht : f s = d • v := by simp [f,y]
  have hp : ‖f s‖ = d := by
    rw [ht,norm_smul,Real.norm_eq_abs,abs_of_pos hd.1,hv,mul_one]
  have h₁ : HasDerivAt f (-arcTangent b s) s := (arc_derivative hh s).const_sub _
  have h₂ : HasDerivAt g (deriv (flight b n x) s) s := hf.hasDerivAt.sub_const _
  have hmin : IsLocalMin (fun t ↦ inner ℝ (f t) (f t)-g t*g t) s := by
    filter_upwards [h₁.continuousAt.norm.tendsto.eventually (Iio_mem_nhds (hp.trans_lt hd.2)),
      h₂.continuousAt.tendsto.eventually (Ioi_mem_nhds (hd.1.trans_eq hc.symm))]
      with t ht' hp'
    have hu : g t ≤ ‖f t‖ := by
      apply sub_le_iff_le_add'.mpr
      refine (disk_triangle hn.1 hx hy (boundary_mem hh t)).trans (add_le_add le_rfl ?_)
      rw [disk_symmetric]
      exact (competitor (disk_chord (boundary_mem hh t) hy) n).trans_eq
        (flat_chord hn (boundary_radius hh t) (le_of_lt ht'))
    change inner ℝ (f s) (f s)-g s*g s ≤ inner ℝ (f t) (f t)-g t*g t
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hc,hp]
    nlinarith [show 0 < g t from hp']
  have h₃ := hmin.hasDerivAt_eq_zero ((pair_derivative h₁ h₁).sub (h₂.mul h₂))
  rw [inner_neg_left,inner_neg_right,real_inner_comm (arcTangent b s),hc,ht,
    real_inner_smul_right,real_inner_comm v] at h₃
  convert hf.hasDerivAt using 1 <;> try rfl
  apply mul_left_cancel₀ hd.1.ne'
  linarith

#print axioms touch
end Helmholtz.Paper.Stationary.Critical
end
