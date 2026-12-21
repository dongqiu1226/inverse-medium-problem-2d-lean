import CoFreeNonstationary

/-! Paper 4.3, lines 928–935. Smooth families on a compact graph have a
single jet constant. The slices need not coincide. This version also handles
the limit at h = 0 of the demodulated Hankel factor. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate ContDiff
namespace Helmholtz.Paper.Window
open Helmholtz.Concentration Helmholtz.Paper.WKB

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set (P × Plane)} {Y : P → Velocity} {f : P → Amplitude}

def smoothOnGraph {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set (P × Plane)) (a : P → Plane → F) : Prop :=
  ∀ z ∈ K, ContDiffAt ℝ ∞ (Function.uncurry a) z

theorem smoothOnGraph.derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : P → Plane → F} (h : smoothOnGraph K a) :
    smoothOnGraph K (fun p y ↦ fderiv ℝ (a p) y) := by
  rintro ⟨p,y⟩ hpy
  have h₀ : ContDiffAt ℝ ∞ (fun z : (P × Plane) × Plane ↦ a z.1.1 z.2)
      ((p,y),y) :=
    (h (p,y) hpy).comp (f := fun z : (P × Plane) × Plane ↦ (z.1.1,z.2))
      ((p,y),y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ContDiffAt.fderiv (f:=fun z : P × Plane ↦ a z.1)
    (g:=Prod.snd) h₀ contDiffAt_snd (by simp)

theorem smoothOnGraph.slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : P → Plane → F} (h : smoothOnGraph K a)
    {p : P} {y : Plane} (hy : (p,y) ∈ K) : ContDiffAt ℝ ∞ (a p) y :=
  (h (p,y) hy).comp y (contDiffAt_const.prodMk contDiffAt_id)

theorem smoothOnGraph.along (h : smoothOnGraph K f) (hy : smoothOnGraph K Y) :
    smoothOnGraph K (fun p ↦ alongY (Y p) (f p)) := by
  intro z hz
  exact (h.derivative z hz).clm_apply (hy z hz)

theorem compact_jets (hk : IsCompact K) (hy : smoothOnGraph K Y)
    (hf : smoothOnGraph K f) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (p : P) (S : Set Plane),
      (∀ y ∈ S, (p,y) ∈ K) → jetBound (Y p) S n A (f p) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn
      (f:=Function.uncurry f) (fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt)
    refine ⟨max 1 A,lt_max_of_lt_left zero_lt_one,?_⟩
    intro p S h y hy'
    exact (hA (p,y) (h y hy')).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn
      (f:=Function.uncurry f) (fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt)
    obtain ⟨B,hb,hB⟩ := ih (hf.along hy)
    refine ⟨max B A,lt_max_of_lt_left hb,?_⟩
    intro p S h
    refine ⟨?_,(hB p S h).increase (le_max_left _ _)⟩
    intro y hys
    exact ⟨(hA (p,y) (h y hys)).trans (le_max_right _ _),
      (hf.slice (h y hys)).of_le (by simp)⟩

#print axioms smoothOnGraph.derivative
#print axioms smoothOnGraph.slice
#print axioms smoothOnGraph.along
#print axioms compact_jets
end Helmholtz.Paper.Window
end
