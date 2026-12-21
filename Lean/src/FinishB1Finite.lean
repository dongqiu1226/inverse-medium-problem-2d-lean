import FinishB1Set
import FinishB1Scattered

/-! The bounded frequency interval in Lemma 5.2. Use the original
real coefficients at every frequency. A continuous extension of their
trace makes the squared difference integrable on the separated pairs. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Simple.PhaseLift (Phase Pair edgeMeasure)
open Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Paper.Stationary (interior BoundedProbe observation_disk_finite
  observation_edge_finite Optics)
open Helmholtz.Paper.WKB (restored wkb_value TwoOrders)
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Optimality.AngularParity.Disk.Wide (finite_field)
open Incoming.Boundary (Collar reference)
open Defect (pole pole_norm)
open Defect.Cone
open scoped Real Topology ContDiff
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {γ A C K B k : ℝ}
    {H : Radial.Profile} {s : Survey} {n : Medium} {o : Observation}

/-- The actual truncated field and a continuous representative of its
boundary values, with a common sup norm for all k ≥ 1. -/
theorem fixed_profiles (d : Collar hs γ) (h : RealCoefficients d) :
    let s := reference d
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n ∈ S, ∀ k : ℝ, 1 ≤ k →
      (∀ x ∈ ball (0:Plane) 1, ∀ t : ℝ, ‖corrected s n k x t‖ ≤ A) ∧
      ∃ F : Pair → ℂ, Continuous F ∧ ∀ z ∈ separated s.b (4*(layout d).r),
        ‖F z‖ ≤ A ∧ F z = wkb k (times s n z.1 z.2) (boundaryBase s n z.1 z.2)
          (boundaryCorrection s n z.1 z.2) := by
  let s := reference d
  let g := layout d
  obtain ⟨φ,a,b,_,_,hφ,ha,hb,h⟩ := h
  obtain ⟨P,hP,hp⟩ := ha.step.1
  obtain ⟨Q,hQ,hq⟩ := hb.step.1
  refine ⟨P+Q,add_nonneg hP hQ,?_⟩
  intro n hn k hk
  let i : S := ⟨n,hn⟩
  let F : Joint → ℂ := fun z => wkb k (φ i z) (a i z) (b i z)
  have hg := Recorded.size g
  have hu (x : Plane) (t : ℝ) (hx : ObservationPair d x t) :
      ‖F (pole s t,x)‖ ≤ P+Q ∧
        F (pole s t,x) = wkb k ((s.model n).travel x t)
          ((s.model n).base x t) ((s.model n).correction x t) := by
    have hz := pair_ball ((pole_norm s t).trans_lt hg)
      ((observed_region d hx).1.trans_lt hg)
    obtain ⟨h₁,_,h₂,h₃,_⟩ := h i x t hx
    refine ⟨wkb_value hk (by simpa using hp i _ hz) (by simpa using hq i _ hz),?_⟩
    unfold F
    rw [h₁,h₂,h₃] <;> rfl
  constructor
  · intro x hx t
    obtain ⟨h₀,he⟩ := hu x t (Or.inl (mem_ball_zero_iff.mp hx).le)
    rw [he] at h₀
    rw [corrected,Optics.field,if_pos (ball_subset_ball s.hd.le hx)]
    exact h₀
  let z : Pair → Joint := fun w => (pole s w.2,pole s w.1)
  have hz : Continuous z :=
    ((boundary_continuous s.b).comp continuous_snd).prodMk
      ((boundary_continuous s.b).comp continuous_fst)
  have hv (w : Pair) : z w ∈ ball (0:Joint) g.R :=
    pair_ball ((pole_norm s _).trans_lt hg) ((pole_norm s _).trans_lt hg)
  have hh {m : ℕ} {f : ↥S → Joint → ℝ} (hf : Jets m 0 (ball 0 g.R) f) :
      Continuous (fun w => f i (z w)) :=
    continuous_iff_continuousAt.mpr fun w =>
      (hf.regular i _ (hv w)).continuousAt.comp hz.continuousAt
  refine ⟨F ∘ z,?_,?_⟩
  · have hf₁ := hh hφ
    have hf₂ := hh ha
    have hf₃ := hh hb
    change Continuous (fun w => wkb k (φ i (z w)) (a i (z w)) (b i (z w)))
    unfold wkb PhaseLift.wave
    have hwave := (Complex.continuous_ofReal.comp
      ((continuous_const (y:=k) |>.mul hf₁).add (continuous_const (y:=π/4))))
    exact (hwave.mul continuous_const).cexp.mul ((Complex.continuous_ofReal.comp hf₂).add
      ((Complex.continuous_ofReal.comp hf₃).div_const _))
  intro w hw
  have hv' : 4*g.r ≤ ‖pole s w.1 - pole s w.2‖ := by
    rw [← dist_eq_norm]
    exact hw
  exact hu _ _ (Or.inr ⟨pole_norm s _,hv'⟩)

/-- Supremum bounds integrated over the physical arclength square. -/
def traceMass (s : Survey) (r A : ℝ) :=
  let ν := (ContinuousBand.endpoints (period s.b)).restrict (separated s.b r)
  Real.sqrt (ν.real univ * A^2)

theorem finite_trace {r : ℝ} {F : Pair → ℂ}
    (hu : Measurable (Function.uncurry (nearObservation o.green n s.b k)))
    (hf : Continuous F)
    (he : ∀ z ∈ separated s.b r, ‖F z‖ ≤ A ∧ F z =
      wkb k (times s n z.1 z.2) (boundaryBase s n z.1 z.2)
        (boundaryCorrection s n z.1 z.2))
    (hb : ∀ z ∈ separated s.b r, ‖nearObservation o.green n s.b k z.1 z.2‖ ≤ B)
    (hc : traceMass s r (B+A) ≤ C/k) :
    remBound (period s.b) k C (separated s.b r)
      (restored k (times s n) (boundaryBase s n) (boundaryCorrection s n)
        (nearObservation o.green n s.b k)) := by
  let L := period s.b
  let E := separated s.b r
  let ν := (ContinuousBand.endpoints L).restrict E
  letI := observation_edge_finite L
  have hE : MeasurableSet E := away_measurable (boundary_continuous s.b) r
  let U := nearObservation o.green n s.b k
  let V := restored k (times s n) (boundaryBase s n) (boundaryCorrection s n) U
  let G := fun z : Pair => ‖U z.1 z.2 - F z‖^2
  have hg : Measurable G := (hu.sub hf.measurable).norm.pow_const 2
  have heq : EqOn (sigSq V) G E := by
    intro z hz
    unfold G
    rw [(he z hz).2] <;> rfl
  have ht : ∀ᵐ z ∂ν, G z ≤ (B+A)^2 := by
    filter_upwards [ae_restrict_mem hE] with z hz
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hb z hz) (he z hz).1)) 2
  have hi : Integrable G ν := (integrable_const ((B+A)^2)).mono' hg.aestronglyMeasurable
    (ht.mono fun z hz => by rw [Real.norm_of_nonneg (show 0 ≤ G z from sq_nonneg _)]; exact hz)
  refine ⟨(integrableOn_congr_fun heq hE).mpr hi,?_⟩
  change (∫ z, sigSq V z ∂ν) ≤ _
  have heq' : sigSq V =ᵐ[ν] G := (ae_restrict_mem hE).mono (fun z hz => heq hz)
  rw [integral_congr_ae heq']
  refine (integral_mono_ae hi (integrable_const _) ht).trans ?_
  rw [integral_const,smul_eq_mul]
  have h₀ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
  change Real.sqrt (ν.real univ * (B+A)^2) ^ 2 ≤ (C/k)^2 at h₀
  rw [Real.sq_sqrt (mul_nonneg measureReal_nonneg (sq_nonneg _))] at h₀
  exact h₀

def bulkMass (s : Survey) (A : ℝ) :=
  Real.sqrt ((perimeter s).real univ * ((interior 1).real univ * A^2))

theorem finite_volume (hu : BoundedProbe (bulk s o n k) B)
    (ha : ∀ x ∈ ball (0:Plane) 1, ∀ t : ℝ, ‖corrected s n k x t‖ ≤ A) :
    Columns.hs (interior 1) (perimeter s) (bulk s o n k-corrected s n k) ≤
      bulkMass s (B+A) := by
  letI : IsFiniteMeasure (perimeter s) := observation_edge_finite _
  letI := observation_disk_finite 1
  let F := bulk s o n k-corrected s n k
  have ht (t : ℝ) : (∫ x, ‖F x t‖^2 ∂interior 1) ≤
      (interior 1).real univ * (B+A)^2 := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const ((B+A)^2)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (show MeasurableSet (ball (0:Plane) 1) from measurableSet_ball)]
        with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hu.2 x t) (ha x hx t))) 2
    rw [integral_const,smul_eq_mul]
  apply Real.sqrt_le_sqrt
  refine (integral_mono_of_nonneg (Eventually.of_forall fun t =>
    integral_nonneg fun x => sq_nonneg _) (integrable_const _) (Eventually.of_forall ht)).trans_eq ?_
  rw [integral_const,smul_eq_mul]

#print axioms fixed_profiles
#print axioms finite_trace
#print axioms finite_volume
end Helmholtz.Simple.Upper.Uniform
end
