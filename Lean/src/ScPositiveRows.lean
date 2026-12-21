import ScLeftUniform
import ScNestedWindow

/-!
Lemma 4.6, lines 1070–1079. Joint continuity after
integration against a fixed, compactly supported row kernel.
Only positivity of the frequency at the evaluation point is
needed. This also treats zeros of χ at the energy endpoints.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap
open Metric


theorem integral_compact_at {X H : Type*} [MetricSpace X] [ProperSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {U : Set X} {p : X} (ho : IsOpen U) (hp : p ∈ U)
    {K : Set Plane} (hk : IsCompact K) (F : X → Plane → H)
    (hc : ∀ q ∈ U, ∀ y, ContinuousAt (Function.uncurry F) (q,y))
    (hz : ∀ q ∈ U, ∀ y ∉ K, F q y = 0) :
    ContinuousAt (fun q ↦ ∫ y, F q y) p := by
  classical
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho p hp
  have hb : closedBall p (r/2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hs
  have h₀ : closedBall p (r/2) ∈ 𝓝 p := closedBall_mem_nhds _ (half_pos hr)
  have hcont : ContinuousOn (Function.uncurry F) (closedBall p (r/2) ×ˢ K) :=
    fun q hq ↦ (hc _ (hb hq.1) q.2).continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall p (r/2)).prod hk).exists_bound_of_continuousOn hcont
  have hi : Integrable (K.indicator (fun _ ↦ B)) :=
    (integrable_indicator_iff hk.measurableSet).mpr (continuous_const.continuousOn.integrableOn_compact hk)
  unfold ContinuousAt
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [h₀] with q hq
    have hq' : Continuous (F q) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact (hc q (hb hq) y).comp (continuousAt_const.prodMk continuousAt_id)
    exact hq'.aestronglyMeasurable
  · filter_upwards [h₀] with q hq
    filter_upwards with y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact hB (q,y) ⟨hq,hy⟩
    rw [indicator_of_notMem hy,hz q (hb hq) y hy,norm_zero]
  filter_upwards with y
  exact (hc p hp y).comp (f := fun q : X => (q,y)) (x := p) (continuousAt_id.prodMk continuousAt_const)

def positiveRows (u : ResolvingRows) :=
  ∀ q : Plane × ℝ, 0 < q.2 → ContinuousAt (fun z : Plane × ℝ ↦ u z.2 z.1) q

variable {κ : SpatialKernel} {h L R D : ℝ} {f : Phase → ℝ}

structure CutRow (h : ℝ) (κ : SpatialKernel) (f : Phase → ℝ) (L R D : ℝ) : Prop where
  cont : Continuous (Function.uncurry (left h κ f))
  zero : ∀ x y, L < ‖x‖ → left h κ f x y = 0
  input : ∀ x y, y ∉ closedBall (0:Plane) (L+R) → left h κ f x y = 0
  bound : ∀ x, ‖x‖ ≤ L → GoodRow h κ (spatialPatch f) x (closedBall (0:Plane) (L+R)) ∧
    rowCost h κ (spatialPatch f) x ≤ D

theorem cut_row (ha : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hp : ∀ z ∈ tsupport f, ‖z.1‖ ≤ L) (hk : Continuous (Function.uncurry κ))
    (hd : ∀ x y, ‖κ x y‖ ≤ D) (hr : 0 ≤ R)
    (hκ : ∀ x y, R < ‖x-y‖ → κ x y = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → CutRow h κ f L R C := by
  obtain ⟨C,hC,g⟩ := left_uniform (A := spatialPatch f) ha hs
    (B := 0) (fun _ ↦ by simp [spatialPatch]) hk hd hr hκ
  refine ⟨C,hC,?_⟩
  intro h hh
  have hz (x y : Plane) (hx : L < ‖x‖) : left h κ f x y = 0 := by
    have he (ξ : Plane) : f (x,ξ) = 0 := by
      by_contra hn
      exact hx.not_ge (hp (x,ξ) (subset_tsupport f hn))
    simp [left,he]
  obtain ⟨hc,gh⟩ := g h hh
  refine ⟨hc,hz,?_,gh L⟩
  intro x y hy
  rcases le_or_gt ‖x‖ L with hx | hx
  · exact (gh L x hx).1.2.2.2 y hy
  exact hz x y hx


theorem masked_positive (hh : 0 < h) (hc : CutRow h κ f L R D)
    {m : Plane → ℝ} (hm : Continuous m) {u : ResolvingRows} (hu : positiveRows u) :
    positiveRows (maskRow h κ (spatialPatch f) m u) := by
  let F := fun z : Plane × ℝ ↦ fun y : Plane ↦
    conj (left h κ f z.1 y) • weighted m (u (Real.sqrt z.2/h)) y
  let U := {z : Plane × ℝ | 0 < z.2}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hF (q : Plane × ℝ) (hq : q ∈ U) (y : Plane) :
      ContinuousAt (Function.uncurry F) (q,y) := by
    change 0 < q.2 at hq
    have h₁ : Continuous (fun z : (Plane × ℝ) × Plane ↦
        (z.2,Real.sqrt z.1.2/h)) := by fun_prop
    have h₂ : Continuous (fun z : (Plane × ℝ) × Plane ↦ left h κ f z.1.1 z.2) :=
      hc.cont.comp ((continuous_fst.fst).prodMk continuous_snd)
    have he := hu (y,Real.sqrt q.2/h)
      (div_pos (Real.sqrt_pos.mpr hq) hh)
    exact (continuous_star.comp h₂).continuousAt.smul
      ((hm.comp continuous_snd).sqrt.continuousAt.smul (he.comp (f := fun z : (Plane × ℝ) × Plane => (z.2, Real.sqrt z.1.2/h)) (x := (q,y)) h₁.continuousAt))
  have hz (q : Plane × ℝ) (_ : q ∈ U) (y : Plane)
      (hy : y ∉ closedBall (0:Plane) (L+R)) : F q y = 0 := by
    simp [F,hc.input _ _ hy]
  intro p hp
  have hi := integral_compact_at ho hp (isCompact_closedBall _ _) F hF hz
  simpa only [F,maskRow,spatialPatch,applyMask,Pi.zero_apply,zero_smul,zero_add,rightRow] using! hi

theorem profile_actual (hh : 0 < h) {g : Phase → ℝ}
    (hc : CutRow h κ f L R D) (hc' : CutRow h κ g L R D)
    {m n : Plane → ℝ} (hm : Continuous m) (hn : Continuous n)
    {u v : ResolvingRows} (hu : positiveRows u) (hv : positiveRows v)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hs : tsupport χ ⊆ Ioi 0) :
    Continuous (bandProfile χ (maskPair h κ (spatialPatch f,spatialPatch g) m n u v)) := by
  refine profile_on_positive hχ ?_ (masked_positive hh hc hm hu)
    (masked_positive hh hc' hn hv)
  intro E he
  have hz : E ∉ tsupport χ := fun h ↦ he.not_gt (hs h)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
    (show E ∈ (tsupport χ)ᶜ from hz)] with t ht
  by_contra h
  exact ht (subset_closure h)

#print axioms integral_compact_at
#print axioms cut_row
#print axioms masked_positive
#print axioms profile_actual

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
