import CoChordGeometry
import Helmholtz.P1ChordGeometry

/-!
Class C. Lemma 5.9, source/main.tex 3171–3185, 3221–3225.
The inner coordinates are a signed impact and an oriented angle.
The polar decomposition is adapted from OuAngle.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Set Metric Filter MeasureTheory
open Helmholtz.Concentration.Lines (plane_norm_square)
open Helmholtz.Concentration.MetricPair Helmholtz.P1ChordArea
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1450000

def asNumber (z : Plane) : ℂ := ⟨z 0,z 1⟩

theorem angle_norm (z : Plane) : ‖asNumber z‖ = ‖z‖ := by
  have he : ‖asNumber z‖^2 = ‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,plane_norm_square]
    simp [asNumber,sq]
  nlinarith [norm_nonneg (asNumber z),norm_nonneg z]

theorem polar_coordinates (z : Plane) :
    ‖z‖ • direction (asNumber z).arg = z := by
  rw [← angle_norm z]
  ext i
  fin_cases i
  · exact Complex.norm_mul_cos_arg (asNumber z)
  · exact Complex.norm_mul_sin_arg (asNumber z)


theorem angle_window (z w : Plane) :
    ∃ θ ∈ Icc (-(Real.pi/2)) (3*Real.pi/2), aligned z w θ := by
  let t := (asNumber (w-z)).arg
  have ht : t ≤ Real.pi := Complex.arg_le_pi _
  have hs : -Real.pi < t := Complex.neg_pi_lt_arg _
  have hp := Real.pi_pos
  by_cases he : -(Real.pi/2) ≤ t
  · exact ⟨t,⟨he,by linarith⟩,polar_coordinates _⟩
  refine ⟨t+2*Real.pi,⟨by linarith,by linarith⟩,?_⟩
  have hd : direction (t+2*Real.pi) = direction t := by
    simp [direction,Real.sin_add_two_pi,Real.cos_add_two_pi]
  rw [aligned,hd]
  exact polar_coordinates _

theorem recover_point (x : Plane) (θ : ℝ) :
    endpoint (θ,intercept x θ) (along x θ) = x := by
  ext i
  fin_cases i
  · change -intercept x θ * Real.sin θ + along x θ * Real.cos θ = x 0
    linarith [horizontal_coordinate x θ]
  change intercept x θ * Real.cos θ + along x θ * Real.sin θ = x 1
  unfold intercept along
  linear_combination x 1 * Real.sin_sq_add_cos_sq θ

theorem choose_chord {x y : Plane} (hx : ‖x‖ = 1/3) (hy : ‖y‖ = 1/3) (hn : x ≠ y)
    (ha : ∀ θ, aligned x y θ → |intercept x θ| ≤ 1/5) :
    ∃ z ∈ valid, start z = x ∧ finish z = y := by
  obtain ⟨θ,ht,hθ⟩ := angle_window x y
  have hs := ha _ hθ
  obtain ⟨hl,hl₁,hl₂⟩ := chord_coordinates hx hy hn hθ hs
  let z : Pair := (θ,intercept x θ)
  have hz : z ∈ valid := ⟨ht,hs⟩
  obtain ⟨he,hp,_⟩ := halfChord_bounds hz
  have hc := orthogonal_split x θ
  rw [hx,hl₁] at hc
  change halfChord z ^ 2 = 1/9 - intercept x θ ^ 2 at he
  have hu : halfChord z = ‖y-x‖/2 := by nlinarith
  refine ⟨z,hz,?_,?_⟩
  · rw [start,hu,← hl₁]
    exact recover_point x θ
  rw [finish,hu,← hl₂]
  have hm := recover_point y θ
  rw [common_intercept hθ] at hm
  exact hm

theorem chord_lipschitz :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun z => (start z,finish z)) valid := by
  have ht : valid = Icc (-(Real.pi/2)) (3*Real.pi/2) ×ˢ Icc (-(1/5)) (1/5) := by
    ext z
    exact and_congr_right (fun _ => abs_le)
  have hf : ContDiffOn ℝ 1 (fun z => (start z,finish z)) valid := by
    intro z hz
    obtain ⟨he,hp,_⟩ := halfChord_bounds hz
    have hs : 1/9-z.2^2 ≠ 0 := by nlinarith
    have hb : ContDiffAt ℝ 1 halfChord z := by
      unfold halfChord
      exact ContDiffAt.sqrt (by fun_prop) hs
    have hd : ContDiffAt ℝ 1 (fun z : Pair => direction z.1) z := by
      rw [show (fun u : Pair => direction u.1) = fun u => Moments.point (Real.cos u.1) (Real.sin u.1)
        from funext fun _ => (Moments.point_eq _ _).symm]
      unfold Moments.point
      fun_prop
    have hg : ContDiffAt ℝ 1 foot z := by
      rw [show foot = fun u => Moments.point (-u.2*Real.sin u.1) (u.2*Real.cos u.1)
        from funext fun _ => (Moments.point_eq _ _).symm]
      unfold Moments.point
      fun_prop
    exact ((hg.add (hb.neg.smul hd)).prodMk (hg.add (hb.smul hd))).contDiffWithinAt
  apply hf.exists_lipschitzOnWith one_ne_zero
  · rw [ht];exact (convex_Icc _ _).prod (convex_Icc _ _)
  rw [ht]
  exact isCompact_Icc.prod isCompact_Icc

#print axioms angle_norm
#print axioms polar_coordinates
#print axioms angle_window
#print axioms recover_point
#print axioms choose_chord
#print axioms chord_lipschitz
end Helmholtz.Concentration.P1S5Geometry
end
