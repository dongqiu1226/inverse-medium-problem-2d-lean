import Mathlib

/-! Local parameter-dependent integration on a compact segment.
The ambient space can be infinite dimensional. Compactness is used
only for the integration variable. Thus no smooth bump function on
the Banach space of C⁴ coefficients is required. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil.Average
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 512

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {x : E}
  {f : E × ℝ → F}

theorem tube {Z : Type} [TopologicalSpace Z] {x : Z} {P : Z × ℝ → Prop}
    (h : ∀ t : I, ∀ᶠ z in 𝓝 (x,t.val), P z) :
    ∀ᶠ y in 𝓝 x, ∀ t : I, P (y,t.val) := by
  have ht : ({x} : Set Z) ×ˢ (Icc (0:ℝ) 1) ⊆ interior {z | P z} := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    obtain rfl : y = x := hy
    exact mem_interior_iff_mem_nhds.mpr (h ⟨t,ht⟩)
  obtain ⟨U,V,hU,_,hu,hv,he⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior ht
  filter_upwards [hU.mem_nhds (hu (mem_singleton x))] with y hy
  exact fun t => interior_subset (he (show (y,t.val) ∈ U ×ˢ V from ⟨hy,hv t.2⟩))

def family (k : ℕ) (f : E × ℝ → F) (x : E) :=
  ∀ t : I, ContDiffAt ℝ k f (x,t.val)

def slice (f : E × ℝ → F) (x : E) (t : I) := f (x,t.val)
def partialD (f : E × ℝ → F) (z : E × ℝ) :=
  fderiv ℝ f z ∘L ContinuousLinearMap.inl ℝ E ℝ
def average (f : E × ℝ → F) (x : E) := ∫ t : I, f (x,t.val)

variable {k : ℕ}

theorem family.around (h : family k f x) : ∀ᶠ y in 𝓝 x, family k f y :=
  tube (P:=fun z => ContDiffAt ℝ k f z) fun t => (h t).eventually (by simp)

theorem family.slice_cont (h : family k f x) : Continuous (slice f x) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h t).continuousAt.tendsto.comp (show Tendsto (fun s : I => (x,s.val)) (𝓝 t) (𝓝 (x,t.val)) from
      (continuous_const.prodMk continuous_subtype_val).continuousAt)

theorem family.bound (h : family k f x) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ t : I, ‖f (y,t.val)‖ ≤ M := by
  obtain ⟨B,hB⟩ := (isCompact_univ (X:=↥I)).exists_bound_of_continuousOn
    h.slice_cont.continuousOn
  refine ⟨B+1,tube (P:=fun z => ‖f z‖ ≤ B+1) ?_⟩
  intro t
  have ht : ‖f (x,t.val)‖ < B+1 :=
    (hB t (mem_univ _)).trans_lt (lt_add_of_pos_right _ one_pos)
  exact ((h t).continuousAt.norm.eventually (gt_mem_nhds ht)).mono
    (fun _ hu => le_of_lt hu)

theorem family.cont (h : family k f x) : ContinuousAt (average f) x := by
  obtain ⟨M,hM⟩ := h.bound
  unfold ContinuousAt average
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : I => M)
    (h.around.mono fun _ hy => hy.slice_cont.aestronglyMeasurable) ?_
    (integrable_const M) ?_
  · exact hM.mono fun _ hy => Eventually.of_forall hy
  exact Eventually.of_forall fun t =>
    (h t).continuousAt.tendsto.comp (show Tendsto (fun y : E => (y,t.val)) (𝓝 x) (𝓝 (x,t.val)) from
      (continuous_id.prodMk continuous_const).continuousAt)

theorem family.parameter_derivative (h : family (k+1) f x) : family k (partialD f) x := by
  intro t
  exact ((h t).fderiv_right (m:=k) (by simp)).clm_comp contDiffAt_const

theorem family.diff (h : family (k+1) f x) :
    HasFDerivAt (average f) (average (partialD f) x) x := by
  obtain ⟨M,hM⟩ := h.parameter_derivative.bound
  let U := {y | family (k+1) f y ∧ ∀ t : I, ‖partialD f (y,t.val)‖ ≤ M}
  have hu : U ∈ 𝓝 x := h.around.and hM
  have hi : Integrable (slice f x) volume := by
    simpa using h.slice_cont.continuousOn.integrableOn_compact (μ:=volume) isCompact_univ
  have hb : ∀ᵐ t : I ∂volume, ∀ y ∈ U, ‖slice (partialD f) y t‖ ≤ M :=
    Eventually.of_forall fun t y hy => hy.2 t
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=slice f) (F':=slice (partialD f)) (μ:=volume) (bound:=fun _ => M) hu
    (h.around.mono fun _ hy => hy.slice_cont.aestronglyMeasurable)
    hi h.parameter_derivative.slice_cont.aestronglyMeasurable hb (integrable_const M) ?_
  exact Eventually.of_forall fun t y hy =>
    ((hy.1 t).differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left y t.val)

theorem smooth (h : family k f x) : ContDiffAt ℝ k (average f) x := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨{y | family 0 f y},h.around,fun y hy => (family.cont hy).continuousWithinAt⟩
  | succ k ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨average (partialD f),⟨{y | family (k+1) f y},h.around,
      fun _ hy => family.diff hy⟩,ih (f:=partialD f) h.parameter_derivative⟩

#print axioms smooth
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil.Average
end
