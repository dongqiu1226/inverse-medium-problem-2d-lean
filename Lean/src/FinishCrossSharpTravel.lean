import FinishB2Travel
import GeMotionFlat

/-!
main.tex 2953–2968. Class C. The positive-order proof divides by
nonzero leading derivatives to solve the stationary equations.
For degree zero the parameter disappears entirely from the metric.
The eikonal identity and the reference phase give unit speed, and the
intrinsic distance and the stationary value both equal the chord.
-/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge.BVP
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 2200000

/-- Same polynomial and smallness conditions as TravelInput, allowing all
natural degrees. The branch J = 0 uses only the order-zero part. -/
def AllDegreeInput (J : ℕ) (m : ℝ) (μ : ℝ → MetricJet) (Φ : ℝ → PhaseJet) : Prop :=
  5 ≤ m ∧ ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀,
    (∀ j ≤ J, ContDiffOn ℝ (J+3 : ℕ) (μ h j) (Metric.ball (0 : Plane) (1/2)) ∧
      ContDiffOn ℝ (J+3 : ℕ) (fun p : Plane × ℝ => Φ h j p.1 p.2)
        ((Metric.ball (0 : Plane) (1/2)) ×ˢ Set.univ) ∧
      ∀ z ∈ Metric.ball (0 : Plane) (1/2), Function.Periodic (Φ h j z) (2*Real.pi)) ∧
    (∀ z ∈ Metric.ball (0 : Plane) (1/2), ∀ θ : ℝ, Φ h 0 z θ = (inner ℝ z (direction θ) : ℂ)) ∧
    Eikonal (μ h) (Φ h) J ∧
    ∀ i ≤ J+1, ∀ j ≤ J+2, ∀ z ∈ Metric.ball (0 : Plane) (1/2), ∀ t : ℝ, |t| ≤ 1 →
      ‖iteratedFDeriv ℝ j (fun w : Plane =>
        iteratedDeriv i (fun s : ℝ => metricValue (μ h) J w (s/h) - 1) t) z‖ ≤
          C * h^(m-1-(j:ℝ))

theorem degree_zero_distance (μ : MetricJet) (z z' : Plane) (u : ℝ) :
    diskDistance μ 0 z z' u = diskDistance μ 0 z z' 0 := by
  simp [diskDistance,metricValue]

theorem degree_zero_phase {μ : MetricJet} {Φ : PhaseJet} {z z' : Plane} {θ : ℝ}
    (hm : MetricSmooth 0 μ) (hb : base_phase Φ) (he : Eikonal μ Φ 0)
    (hz : z ∈ BTwo.K) (hz' : z' ∈ BTwo.K)
    (hθ : ‖z'-z‖ • direction θ = z'-z) :
    substituted Φ 0 z z' θ 0 1 0 = 0 ∧
    substituted Φ 0 z z' θ 0 0 0 = (distanceCoeff (diskDistance μ 0 z z') 0 : ℂ) := by
  have endpt : chord z z' 1 = z' := by unfold chord; rw [one_smul]; abel
  have hf : (fun u : ℝ => Φ 0 z' u - Φ 0 z u) =
      (fun u : ℝ => ((‖z'-z‖ * Real.cos (u-θ) : ℝ) : ℂ)) := by
    funext u
    have hh := chord_cosine z z' θ 1 u hθ
    rw [endpt,one_mul] at hh
    rw [hb z' (K_sub_U hz') u,hb z (K_sub_U hz) u,← Complex.ofReal_sub,hh]
  have hd := (leading_derivatives ‖z'-z‖ θ).1
  rw [← hf] at hd
  have ha : Φ 0 z' θ - Φ 0 z θ = (‖z'-z‖:ℂ) := by
    simpa only [sub_self,Real.cos_zero,mul_one] using congrFun hf θ
  constructor
  · simpa [substituted] using hd
  simp [substituted,distanceCoeff,zero_travel hm hb he hz hz' hθ,ha]

theorem lemma_B_2_zero {m : ℝ} {μ : ℝ → MetricJet} {Φ : ℝ → PhaseJet}
    (h : AllDegreeInput 0 m μ Φ) : TravelConclusion 0 μ Φ := by
  obtain ⟨_,_,h₀,_,hh₀,hh⟩ := h
  constructor
  · refine ⟨h₀,hh₀,?_⟩
    intro h hu z hz z' hz' _ θ hθ
    obtain ⟨smooth,base,eik,_⟩ := hh h hu
    have hm : MetricSmooth 0 (μ h) := fun j hj => (smooth j hj).1
    have hφ := degree_zero_phase (Φ:=Φ h) hm base eik hz hz' hθ
    have hd : diskDistance (μ h) 0 z z' = fun _ : ℝ => diskDistance (μ h) 0 z z' 0 :=
      funext (degree_zero_distance (μ h) z z')
    refine ⟨?_,0,?_,?_⟩
    · rw [hd]
      exact contDiffAt_const
    · intro j hj
      rw [show j = 0 by omega]
      exact hφ.1
    intro j hj
    rw [show j = 0 by omega]
    exact hφ.2
  intro c₀ _
  refine ⟨1,1,one_pos,one_pos,?_⟩
  intro h hh z _ z' _ _
  have hp : 0 < h := hh.1
  dsimp only
  rw [degree_zero_distance (μ h) z z' 1]
  simpa [distanceCoeff] using hp.le

theorem lemma_B_2_all_degrees (ho : PathOmega) (hd : SmoothInitialValue) :
    ∀ J m μ Φ, AllDegreeInput J m μ Φ → TravelConclusion J μ Φ := by
  intro J m μ Φ h
  rcases Nat.eq_zero_or_pos J with rfl | hj
  · exact lemma_B_2_zero h
  exact lemma_B_2_from_calculus ho hd J m μ Φ ⟨hj,h⟩

#print axioms degree_zero_distance
#print axioms degree_zero_phase
#print axioms lemma_B_2_zero
#print axioms lemma_B_2_all_degrees
end Helmholtz.Concentration.BTwo.Ge.BVP
end
