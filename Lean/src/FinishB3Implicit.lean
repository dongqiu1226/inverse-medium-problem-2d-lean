import FinishB3Compact

/-! Quantitative bootstrap on a compact set of invertible operators.
Only the first derivative is known at the start. The same argument is
applied to the Volterra equation and the endpoint equation. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1024

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s : Set E} {K : Set F} {f : ι → E → F} {g : F → G} {β : ℝ} {n : ℕ}

theorem Step.smooth (h : Step β s f) (hk : IsCompact K) (hm : ∀ i, MapsTo (f i) s K)
    (hg : ∀ y ∈ K, ContDiffAt ℝ ∞ g y) :
    Step β s (fun i x => g (f i x)) := by
  have h₁ : Step 1 K (fun _ : ι => g) :=
    compact_step hk (fun y hy => (hg y hy).of_le (by simp)) zero_le_one le_rfl
  obtain ⟨⟨B,hB,b⟩,L,hL,l⟩ := h₁
  obtain ⟨C,hC,c⟩ := h.2
  refine ⟨⟨B,hB,fun i x hx => b i _ (hm i hx)⟩,L*C,by positivity,?_⟩
  intro i x hx y hy
  have hh := l i _ (hm i hx) _ (hm i hy)
  rw [Real.rpow_one] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (c i _ hx _ hy) hL)

theorem Jets.smooth (h : Jets n β s f) (hs : IsOpen s)
    (hk : IsCompact K) (hm : ∀ i, MapsTo (f i) s K)
    (hg : ∀ y ∈ K, ContDiffAt ℝ ∞ g y) :
    Jets n β s (fun i x => g (f i x)) := by
  induction n generalizing G with
  | zero =>
    apply Jets.base _ (h.step.smooth hk hm hg)
    exact fun i x hx => ((hg _ (hm i hx)).of_le (by simp)).comp x (h.regular i x hx)
  | succ n ih =>
    have hl : ∀ y ∈ K, ContDiffAt ℝ ∞ (fderiv ℝ g) y :=
      fun y hy => (hg _ hy).fderiv_right (by simp)
    exact Jets.raise hs (h.step.smooth hk hm hg)
      ((ih h.down hl).compL hs h.derivative)
      fun i x hx => ((hg _ (hm i hx)).differentiableAt (by simp)).hasFDerivAt.comp x
        (h.diff i hx).hasFDerivAt

theorem Jets.bootstrap {a : ι → F → G} {V : Set (F →L[ℝ] G)}
    {Q : (F →L[ℝ] G) → (E →L[ℝ] F)}
    (hs : IsOpen s) (hc : Convex ℝ s) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hmap : ∀ i, MapsTo (f i) s K) (hf : Size s f)
    (ha : Jets (n+1) β K a) (hv : IsCompact V)
    (hV : ∀ i, ∀ x ∈ s, fderiv ℝ (a i) (f i x) ∈ V)
    (hq : ∀ y ∈ V, ContDiffAt ℝ ∞ Q y)
    (hd : ∀ i, ∀ x ∈ s, HasFDerivAt (f i) (Q (fderiv ℝ (a i) (f i x))) x) :
    Jets (n+1) β s f := by
  obtain ⟨C,hC⟩ := hv.exists_bound_of_continuousOn
    (show ContinuousOn Q V from fun y hy => (hq _ hy).continuousAt.continuousWithinAt)
  have hl : Modulus 1 s f := by
    refine Lips_of_size hc (fun i x hx => (hd i x hx).differentiableAt) ⟨|C|,abs_nonneg _,?_⟩
    intro i x hx
    rw [first,(hd i x hx).fderiv]
    exact (hC _ (hV i _ hx)).trans (le_abs_self _)
  have h₀ := hf.weaken hl hb hu
  suffices ∀ j, j ≤ n+1 → Jets j β s f from this _ le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    apply Jets.base _ h₀
    intro i x hx
    rw [contDiffAt_zero]
    exact ⟨s,hs.mem_nhds hx,fun y hy => (hd i y hy).continuousAt.continuousWithinAt⟩
  | succ j ih =>
    intro hj
    have h₁ := (ha.derivative.shrink (show j ≤ n by omega)).compose hs hb (ih (by omega)) hl hmap
    exact Jets.raise hs h₀ (h₁.smooth hs hv (fun i _ hx => hV i _ hx) hq) hd

theorem Jets.finite_smooth [FiniteDimensional ℝ F] (h : Jets n β s f) (hs : IsOpen s)
    (hg : ContDiff ℝ ∞ g) : Jets n β s (fun i x => g (f i x)) := by
  obtain ⟨B,_,hb⟩ := h.step.1
  exact h.smooth hs (isCompact_closedBall (0:F) B)
    (fun i x hx => mem_closedBall_zero_iff.mpr (hb i x hx)) (fun _ _ => hg.contDiffAt)

theorem Jets.separated [FiniteDimensional ℝ F] (h : Jets n β s f) (hs : IsOpen s)
    {U : Set F} (hu : IsClosed U) (hm : ∀ i, MapsTo (f i) s U)
    (hg : ∀ y ∈ U, ContDiffAt ℝ ∞ g y) : Jets n β s (fun i x => g (f i x)) := by
  obtain ⟨B,_,hb⟩ := h.step.1
  exact h.smooth hs ((isCompact_closedBall (0:F) B).inter_right hu)
    (fun i x hx => ⟨mem_closedBall_zero_iff.mpr (hb i x hx),hm i hx⟩)
    (fun _ hy => hg _ hy.2)
end Helmholtz.Simple.Upper.Uniform
end
