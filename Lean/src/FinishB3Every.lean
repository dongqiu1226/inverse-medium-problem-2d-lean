import FinishB3Mixed
import FinishB3Times
import NextB3Fixed

/-! Estimates on every bounded ball, with the same index for the
medium and all fields. Composition at exponent zero needs no separate
Lipschitz estimate on the change of variables. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n k : ℕ} {s : Set E} {t : Set F} {f : ι → E → F} {g : ι → F → G}

theorem Step.pull (h : Step 0 t g) (hm : ∀ i, MapsTo (f i) s t) :
    Step 0 s (fun i x => g i (f i x)) := by
  obtain ⟨A,hA,hb⟩ := h.1
  exact Size.step_zero ⟨A,hA,fun i _ hx => hb i _ (hm i hx)⟩

theorem Jets.pull (h : Jets n 0 t g) (hs : IsOpen s) (q : Jets n 0 s f)
    (hm : ∀ i, MapsTo (f i) s t) : Jets n 0 s (fun i x => g i (f i x)) := by
  induction n generalizing G with
  | zero =>
    apply Jets.base _ (h.step.pull hm)
    exact fun i x hx => (h.regular i _ (hm i hx)).comp x (q.regular i x hx)
  | succ n ih =>
    have hv := ih h.derivative q.down
    exact Jets.raise hs (h.step.pull hm) (hv.compL hs q.derivative)
      fun i x hx => (h.diff i (hm i hx)).hasFDerivAt.comp x (q.diff i hx).hasFDerivAt

def Every (n : ℕ) (f : ι → E → F) := ∀ R : ℝ, Jets n 0 (ball 0 R) f

theorem Every.contDiff (h : Every n f) (i : ι) : ContDiff ℝ n (f i) :=
  contDiff_iff_contDiffAt.mpr fun x => (h (‖x‖+1)).regular i x
    (mem_ball_zero_iff.mpr (lt_add_of_pos_right _ one_pos))

theorem Every.shrink (h : Every n f) (hk : k ≤ n) : Every k f :=
  fun R => (h R).shrink hk

theorem Every.down (h : Every (n+1) f) : Every n f := fun R => (h R).down

theorem Every.derivative (h : Every (n+1) f) : Every n (first f) :=
  fun R => (h R).derivative

theorem Every.pull (h : Every n g) (hs : IsOpen s) (q : Jets n 0 s f) :
    Jets n 0 s (fun i x => g i (f i x)) := by
  obtain ⟨A,_,ha⟩ := q.step.1
  exact (h (A+1)).pull hs q fun i x hx =>
    mem_ball_zero_iff.mpr ((ha i x hx).trans_lt (lt_add_of_pos_right _ one_pos))

theorem Every.comp (h : Every n g) (q : Every n f) :
    Every n (fun i x => g i (f i x)) := fun R => h.pull isOpen_ball (q R)

theorem Every.smooth [FiniteDimensional ℝ F] (h : Every n f) {u : F → G}
    (hu : ContDiff ℝ ∞ u) : Every n (fun i x => u (f i x)) :=
  fun R => (h R).finite_smooth isOpen_ball hu

theorem Every.fixed (x : F) : Every n (fun _ : ι => fun _ : E => x) :=
  fun _ => Jets.constant _ _

theorem Every.linear (T : E →L[ℝ] F) : Every n (fun _ : ι => ⇑T) :=
  fun R => Jets.dilation R T le_rfl zero_le_one

theorem Every.mul {a b : ι → E → ℝ} (ha : Every n a) (hb : Every n b) :
    Every n (fun i x => a i x * b i x) :=
  fun R => (ha R).bilinear isOpen_ball (hb R) (ContinuousLinearMap.lsmul ℝ ℝ)

theorem Every.add {a b : ι → E → F} (ha : Every n a) (hb : Every n b) :
    Every n (fun i x => a i x + b i x) :=
  fun R => (ha R).add isOpen_ball (hb R)

theorem Every.prod {a : ι → E → F} {b : ι → E → G} (ha : Every n a) (hb : Every n b) :
    Every n (fun i x => (a i x,b i x)) :=
  fun R => (ha R).prod isOpen_ball (hb R)

theorem Every.applyL {a : ι → E → F →L[ℝ] G} (ha : Every n a) (h : Every n f) :
    Every n (fun i x => a i x (f i x)) :=
  fun R => (ha R).applyL isOpen_ball (h R)

end Helmholtz.Simple.Upper.Uniform
end
