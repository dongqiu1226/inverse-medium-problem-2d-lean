import HourBEntrance

/-! Convert an incoming geodesic of optical flight time T to a
competitor on [0,1]. The arclength element, length and initial
tangential derivative are computed, not assumed. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open Helmholtz.Simple.OpticalVariation
open Helmholtz.Simple.Rigidity (arcTangent momentum phases Traces Family circulation
  tangential density time)
open Helmholtz.Convexity (components solution)
open Set Filter MeasureTheory Metric
open scoped Real Topology ContDiff
set_option maxHeartbeats 1700000

def flight (n : Medium) (b : ℝ) (q : ℝ × ℝ) :=
  incomingPath n b q (selected n b q)

def normalized (b : ℝ) (n : Medium) : Family :=
  fun s p t ↦ (actualFlow b n (s,p) (actualExit b n (s,p)*t)).1

variable {b s p t : ℝ} {n : Medium} {q : ℝ × ℝ}

theorem flight.start (h : flight n b q) :
    solution n (b • radial (q.1/b)) (entryVelocity b q) (actualFlow b n q) := h.1

theorem flight.positive (h : flight n b q) : 0 < actualExit b n q := h.2.1

theorem flight.time_mem (h : flight n b q) (ht : t ∈ seg) :
    actualExit b n q*t ∈ Icc (0:ℝ) (actualExit b n q) :=
  ⟨mul_nonneg h.positive.le ht.1,mul_le_of_le_one_right h.positive.le ht.2⟩

theorem flight.path (h : flight n b q) (t : ℝ) :
    HasDerivAt (normalized b n q.1 q.2)
      (actualExit b n q • (actualFlow b n q (actualExit b n q*t)).2) t := by
  have hd := (components h.start (actualExit b n q*t)).1
  simpa only [mul_one,Function.comp_def,normalized] using!
    hd.scomp t ((hasDerivAt_id' t).const_mul (actualExit b n q))

theorem flight.regular (h : flight n b q) :
    ContDiff ℝ 1 (normalized b n q.1 q.2) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (h.path t).differentiableAt,?_⟩
  have hc : Continuous (fun t ↦ (actualFlow b n q t).2) :=
    continuous_iff_continuousAt.mpr fun t ↦ (components h.start t).2.continuousAt
  rw [funext fun t ↦ (h.path t).deriv]
  exact (continuous_const (y := actualExit b n q)).smul (hc.comp ((continuous_const (y := actualExit b n q)).mul continuous_id))

theorem flight.derivative (h : flight n b q) (ht : t ∈ seg) :
    derivWithin (normalized b n q.1 q.2) seg t =
      actualExit b n q • (actualFlow b n q (actualExit b n q*t)).2 :=
  (h.path t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ ht)

theorem flight.speed (h : flight n b q) (ht : t ∈ seg) :
    density n.n (normalized b n q.1 q.2) t = actualExit b n q := by
  let z := actualFlow b n q (actualExit b n q*t)
  have he : n.n z.1 * ‖z.2‖^2 = 1 := h.2.2.2.2 _ (h.time_mem ht)
  have hh := congrArg Real.sqrt he
  rw [Real.sqrt_mul (n.pos _).le,Real.sqrt_sq (norm_nonneg _),Real.sqrt_one] at hh
  rw [density,spd,h.derivative ht,norm_smul,Real.norm_of_nonneg h.positive.le]
  change Real.sqrt (n.n z.1)*(actualExit b n q*‖z.2‖) = _
  rw [mul_left_comm,hh,mul_one]

theorem flight.length_eq (h : flight n b q) :
    length n.n (normalized b n q.1 q.2) = actualExit b n q := by
  calc
    _ = ∫ _t in (0:ℝ)..1, actualExit b n q := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact h.speed ht
    _ = _ := by simp

theorem flight.constant (h : flight n b q) : constantSpeed n.n (normalized b n q.1 q.2) :=
  fun _ ht ↦ (h.speed ht).trans h.length_eq.symm

theorem flight.tangent (h : flight n b q) :
    tangential b (normalized b n q.1 q.2) q.1 = length n.n (normalized b n q.1 q.2)*q.2 := by
  rw [tangential,h.derivative (show (0:ℝ) ∈ seg from ⟨le_rfl,zero_le_one⟩),
    mul_zero,h.start.1,h.length_eq,real_inner_smul_right,real_inner_comm,momentum_eq]

theorem flight.resident (h : flight n b q) (hb : 1 < b) :
    MapsTo (normalized b n q.1 q.2) seg (disk b) := by
  intro t ht
  let T := actualExit b n q
  rcases (h.time_mem ht).1.eq_or_lt with hz|hz
  · change (actualFlow b n q (T*t)).1 ∈ disk b
    rw [show T*t = 0 from hz.symm,h.start.1,position_eq]
    exact mem_closedBall_zero_iff.mpr (boundary_radius (zero_lt_one.trans hb) q.1).le
  rcases (h.time_mem ht).2.eq_or_lt with hf|hf
  · change (actualFlow b n q (T*t)).1 ∈ disk b
    rw [show T*t = T from hf]
    exact mem_closedBall_zero_iff.mpr h.2.2.1.le
  exact mem_closedBall_zero_iff.mpr (h.2.2.2.1 _ ⟨hz,hf⟩).le

/-- An unwrapped exit angle and the minimizing property. -/
structure ExitChart (b : ℝ) (n : Medium) (U : Traces) : Prop where
  continuous : ∀ s, ContinuousOn (U s) phases
  onto : ∀ s, SurjOn (U s) momentum (Ioo 0 (circulation b))
  exit : ∀ s, ∀ p ∈ momentum, U s p ∈ Ioo (0:ℝ) (circulation b) ∧
    (actualFlow b n (s,p) (actualExit b n (s,p))).1 = boundaryPoint b (s+U s p) ∧
    time b n.n s (s+U s p) = actualExit b n (s,p)

theorem normalized_lens (hb : 1 < b) (hn : SimpleDisc n b)
    {U : Traces} (hu : ExitChart b n U) :
    Rigidity.Lens b n.n U (normalized b n) := by
  intro s
  refine ⟨hu.continuous s,hu.onto s,?_⟩
  intro p hp
  have h : flight n b (s,p) := all_flights hb hn s hp
  obtain ⟨h₁,h₂,h₃⟩ := hu.exit s p hp
  refine ⟨h₁,⟨h.regular.contDiffOn,?_,?_,h.resident hb⟩,
    h.constant,h₃.trans h.length_eq.symm,h.tangent⟩
  · rw [normalized,mul_zero,h.start.1,position_eq]
  rw [normalized,mul_one]
  exact h₂

#print axioms normalized_lens
end Helmholtz.Simple.Upper.Incoming
end
