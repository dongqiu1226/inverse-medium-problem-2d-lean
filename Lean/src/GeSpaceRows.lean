import GeSpatialWords

/-!
Appendix B.2, lines 2958 and 2990. Classification A/C.
The last coordinate here is the real rescaled metric parameter.
Finite commutation of derivatives identifies the exact order used by
the spatial symbol estimate and the order required along a curve.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def spatial (f : Point → ℝ) : Indices → Point → ℝ
  | [] => f
  | l::w => axis (spatial f w) (spatialVec l)

def slot (f : Point → ℝ) (i : ℕ) (w : Indices) :=
  spatial (axisN f angularVec i) w

def defect (M : MetricFamily) (q : Point) := M q.1 q.2 - 1

variable {N k i : ℕ} {w : Indices} {f : Point → ℝ} {z : Plane} {s : ℝ} {q : Point}

theorem NearC.space_real (h : NearC N f (z,s)) :
    NearC N (fun y ↦ f (y,s)) z := by
  have hi : ContDiff ℝ N (fun y : Plane ↦ (y,s)) := contDiff_id.prodMk contDiff_const
  exact h.comp (f := fun y => (y,s)) (NearC.of_contDiff hi z)

theorem axis_real (hf : DifferentiableAt ℝ f (z,s)) (l : Fin 2) :
    fderiv ℝ (fun y ↦ f (y,s)) z (basisVec l) = axis f (spatialVec l) (z,s) := by
  have hc : HasFDerivAt (fun _ : Plane ↦ s) (0 : Plane →L[ℝ] ℝ) z := hasFDerivAt_const _ _
  have hi : HasFDerivAt (fun y : Plane ↦ y) (ContinuousLinearMap.id ℝ Plane) z :=
    (ContinuousLinearMap.id ℝ Plane).hasFDerivAt
  have hd := hf.hasFDerivAt.comp z (hi.prodMk hc)
  change fderiv ℝ (f ∘ fun y ↦ (y,s)) z (basisVec l) = _
  rw [hd.fderiv]
  simp [axis,spatialVec]

theorem NearC.spatial_at (h : NearC N f q) (hn : k+w.length ≤ N) :
    NearC k (spatial f w) q := by
  induction w generalizing k with
  | nil => exact h.mono (by simpa using hn)
  | cons l w ih => exact (ih (k := k+1) (by simp at hn; omega)).axis_at _ le_rfl

theorem NearC.slot_at (h : NearC N f q) (hn : k+i+w.length ≤ N) :
    NearC k (slot f i w) q :=
  (h.iterate angularVec (m := k+w.length) (by omega : k+w.length+i ≤ N)).spatial_at le_rfl

theorem spatial_slice (h : NearC N f (z,s)) (hn : w.length ≤ N) :
    spatial f w (z,s) = word (fun x ↦ f (x,s)) w z := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih =>
    simp at hn
    have h₁ : NearC 1 (spatial f w) (z,s) := h.spatial_at (by omega)
    rw [spatial,← axis_real (h₁.diff le_rfl),word]
    apply axis_congr
    have hc : ContinuousAt (fun y ↦ (y,s)) z :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hc.eventually h.around] with y hy
    exact ih hy (by omega)

theorem swap_time (h : NearC N f q) (hn : w.length+1 ≤ N) :
    axis (spatial f w) angularVec q = spatial (axis f angularVec) w q := by
  induction w generalizing q with
  | nil => rfl
  | cons l w ih =>
    simp at hn
    have h₁ : NearC 2 (spatial f w) q := h.spatial_at (by omega)
    simp only [spatial]
    rw [h₁.interchange le_rfl]
    apply axis_congr
    filter_upwards [h.around] with y hy
    exact ih hy (by omega)

theorem slot_time (h : NearC N f q) (hn : i+w.length+1 ≤ N) :
    axis (slot f i w) angularVec q = slot f (i+1) w q := by
  have h₁ : NearC (w.length+1) (axisN f angularVec i) q :=
    h.iterate _ (by omega)
  exact swap_time h₁ le_rfl

theorem slot_words (h : NearC N f (z,s)) (hn : i+w.length ≤ N) :
    slot f i w (z,s) = word (fun y ↦ iteratedDeriv i (fun u ↦ f (y,u)) s) w z := by
  have h₁ : NearC w.length (axisN f angularVec i) (z,s) :=
    h.iterate _ (by omega)
  rw [slot,spatial_slice h₁ le_rfl]
  apply word_congr
  have hc : ContinuousAt (fun y ↦ (y,s)) z :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hc.eventually h.around] with y hy
  have ht : Straight (fun u : ℝ ↦ (y,u)) angularVec :=
    fun t ↦ (hasDerivAt_const _ _).prodMk (hasDerivAt_id' t)
  exact (line_iterate ht hy (by omega : i ≤ N)).symm

theorem slot_bound (h : NearC N f (z,s)) (hn : i+w.length ≤ N) :
    |slot f i w (z,s)| ≤
      ‖iteratedFDeriv ℝ w.length (fun y ↦ iteratedDeriv i (fun u ↦ f (y,u)) s) z‖ := by
  have h₁ : NearC w.length (axisN f angularVec i) (z,s) :=
    h.iterate _ (by omega)
  rw [slot_words h hn]
  apply word_bound (N := w.length) _ le_rfl
  apply h₁.space_real.congr
  have hc : ContinuousAt (fun y ↦ (y,s)) z :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hc.eventually h.around] with y hy
  have ht : Straight (fun u : ℝ ↦ (y,u)) angularVec :=
    fun t ↦ (hasDerivAt_const _ _).prodMk (hasDerivAt_id' t)
  exact line_iterate ht hy (by omega : i ≤ N)

#print axioms NearC.space_real
#print axioms axis_real
#print axioms NearC.spatial_at
#print axioms NearC.slot_at
#print axioms spatial_slice
#print axioms swap_time
#print axioms slot_time
#print axioms slot_words
#print axioms slot_bound
end Helmholtz.Concentration.BTwo.Ge
end
