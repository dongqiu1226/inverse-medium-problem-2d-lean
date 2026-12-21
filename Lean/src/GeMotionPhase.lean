import GeMotion

/-!
Appendix B.2, lines 2951–2988. Classification C.
Trace equations for the phase, its angular derivative and both
components of its gradient, along the very same Hamilton curve.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {J i : ℕ} {x p : Trajectory} {g : Multiplier} {μ : MetricJet}
  {Φ : PhaseJet} {θ t : ℝ}

theorem phase_at (hf : localSmooth J x) (hi : positionInside x)
    (hp : PhaseSmooth J Φ) (ht : t ∈ seg) (hj : i ≤ J) (θ : ℝ) :
    NearC (J+1) (ambient (fun s => sample Φ (x s) i)) (t,0,θ) :=
  ((hp.local_at hj (hi t ht) θ).mono (by omega : J+1 ≤ J+3)).comp (f := scene x) (hf.scene_at ht θ)

theorem angle_at (hf : localSmooth J x) (hi : positionInside x)
    (hp : PhaseSmooth J Φ) (ht : t ∈ seg) (hj : i ≤ J) (θ : ℝ) :
    NearC (J+1) (ambient (fun s => sampleA Φ (x s) i)) (t,0,θ) :=
  ((angle_smooth (hp.local_at hj (hi t ht) θ)).mono (by omega : J+1 ≤ J+2)).comp
    (f := scene x) (hf.scene_at ht θ)

theorem gradient_at (hf : localSmooth J x) (hi : positionInside x)
    (hp : PhaseSmooth J Φ) (ht : t ∈ seg) (hj : i ≤ J) (θ : ℝ) (l : Fin 2) :
    NearC (J+1) (ambient (fun s => sampleG Φ (x s) l i)) (t,0,θ) :=
  ((first_smooth (hp.local_at hj (hi t ht) θ) l).mono (by omega : J+1 ≤ J+2)).comp
    (f := scene x) (hf.scene_at ht θ)

theorem gradient_regular (hf : localSmooth J x) (hi : positionInside x)
    (hp : PhaseSmooth J Φ) (ht : t ∈ seg) (θ : ℝ) :
    regularV J θ (sampleG Φ (x t)) := by
  intro l i hj
  exact smooth_slice ((gradient_at hf hi hp ht hj θ l).mono (by omega))

theorem turn_regular (hf : localSmooth J x) (hi : positionInside x)
    (hp : PhaseSmooth J Φ) (ht : t ∈ seg) (θ : ℝ) :
    regularV J θ (sampleT Φ (x t)) := by
  intro l i hj
  have h : NearC (J+1) (ambient (fun s => sampleT Φ (x s) l i)) (t,0,θ) :=
    (turn_smooth (hp.local_at hj (hi t ht) θ) l).comp (f := scene x) (hf.scene_at ht θ)
  exact smooth_slice (h.mono (by omega))

theorem hessian_regular (hf : localSmooth J x) (hi : positionInside x)
    (hp : PhaseSmooth J Φ) (ht : t ∈ seg) (θ : ℝ) (l : Fin 2) :
    regularV J θ (sampleH Φ (x t) l) := by
  intro k i hj
  have h : NearC (J+1) (ambient (fun s => sampleH Φ (x s) l k i)) (t,0,θ) :=
    (hessian_smooth (hp.local_at hj (hi t ht) θ) l k).comp (f := scene x) (hf.scene_at ht θ)
  exact smooth_slice (h.mono (by omega))

theorem phase_trace (hf : localSmooth J x) (hi : positionInside x)
    (hp : PhaseSmooth J Φ) (hl : localLaws J μ x p g) (hj : i ≤ J) (θ : ℝ) :
    TableTrace J θ (fun t => sample Φ (x t) i)
      (fun t => along (factorC g t) (momentumC p t) (sampleG Φ (x t)) i) := by
  apply table_trace (fun _ ht => phase_at hf hi hp ht hj θ)
  intro t ht
  apply time_axis_eq (phase_at hf hi hp (inside ht) hj θ)
  filter_upwards [hl.nearby hf hi ht θ] with y hy
  exact phase_chain (c := fun s => x s y.2.1) (t := y.1)
    hy.1 (hp.local_at hj hy.2.2 y.2.2)

theorem angle_trace (hf : localSmooth J x) (hi : positionInside x)
    (hp : PhaseSmooth J Φ) (hl : localLaws J μ x p g) (hj : i ≤ J) (θ : ℝ) :
    TableTrace J θ (fun t => sampleA Φ (x t) i)
      (fun t => along (factorC g t) (momentumC p t) (sampleT Φ (x t)) i) := by
  apply table_trace (fun _ ht => angle_at hf hi hp ht hj θ)
  intro t ht
  apply time_axis_eq (angle_at hf hi hp (inside ht) hj θ)
  filter_upwards [hl.nearby hf hi ht θ] with y hy
  exact angle_chain (c := fun s => x s y.2.1) (t := y.1)
    hy.1 (hp.local_at hj hy.2.2 y.2.2)

theorem gradient_trace (hf : localSmooth J x) (hi : positionInside x)
    (hp : PhaseSmooth J Φ) (hl : localLaws J μ x p g) (hj : i ≤ J) (θ : ℝ) (l : Fin 2) :
    TableTrace J θ (fun t => sampleG Φ (x t) l i)
      (fun t => along (factorC g t) (momentumC p t) (sampleH Φ (x t) l) i) := by
  apply table_trace (fun _ ht => gradient_at hf hi hp ht hj θ l)
  intro t ht
  apply time_axis_eq (gradient_at hf hi hp (inside ht) hj θ l)
  filter_upwards [hl.nearby hf hi ht θ] with y hy
  exact gradient_chain (c := fun s => x s y.2.1) (t := y.1)
    hy.1 (hp.local_at hj hy.2.2 y.2.2) l

#print axioms phase_at
#print axioms angle_at
#print axioms gradient_at
#print axioms gradient_regular
#print axioms turn_regular
#print axioms hessian_regular
#print axioms phase_trace
#print axioms angle_trace
#print axioms gradient_trace
end Helmholtz.Concentration.BTwo.Ge
end
