import CoSidesAB

/-! Paper 4.3–4.6. Pair an arbitrary continuous kernel with a sum of
a point mass and an integrable density. The continuity in all remaining
variables is local and does not require a global kernel bound. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate ContDiff
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (timeKernel)

def evaluateRow (x : Plane) (a : ℂ) (g u : Plane → ℂ) :=
  a * u x + ∫ z : Plane, g z * u z

theorem compact_factor {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : X → ℂ} (hf : HasCompactSupport f) (g : X → ℂ) :
    HasCompactSupport (fun x ↦ f x * g x) := by
  apply IsCompact.of_isClosed_subset hf (isClosed_tsupport _)
  apply closure_mono
  intro x hx hz
  exact hx (by simp [show f x = 0 from hz])

theorem compact_integrable {g u : Plane → ℂ} (hg : Continuous g)
    (hs : HasCompactSupport g) (hu : Continuous u) :
    Integrable (fun z ↦ g z * u z) volume :=
  (hg.mul hu).integrable_of_hasCompactSupport (compact_factor hs u)

theorem integrated_cont {X Z : Type*} [MetricSpace X] [ProperSpace X]
    [MetricSpace Z] [MeasureSpace Z] [BorelSpace Z]
    [IsFiniteMeasureOnCompacts (volume : Measure Z)]
    {g : Z → ℂ} {F : X → Z → ℂ} (hg : Continuous g)
    (hs : HasCompactSupport g) (hF : Continuous (Function.uncurry F)) :
    Continuous (fun s ↦ ∫ z : Z, g z * F s z) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hk := (isCompact_closedBall s 1).prod (show IsCompact (tsupport g) from hs)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hF.continuousOn
  apply continuousAt_of_dominated (bound:=fun z ↦ ‖g z‖ * C)
  · exact Filter.Eventually.of_forall fun t ↦
      (hg.mul (hF.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds s zero_lt_one] with t ht
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : g z = 0
    · simp [hz]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (t,z) ⟨ht,subset_closure hz⟩) (norm_nonneg _)
  · exact (hg.integrable_of_hasCompactSupport hs).norm.mul_const C
  · exact Filter.Eventually.of_forall fun z ↦
      (continuous_const.mul (hF.comp (continuous_id.prodMk continuous_const))).continuousAt

theorem row_cont {X : Type*} [MetricSpace X] [ProperSpace X]
    (x : Plane) (a : ℂ) {g : Plane → ℂ} {F : X → Plane → ℂ} (hg : Continuous g)
    (hs : HasCompactSupport g) (hF : Continuous (Function.uncurry F)) :
    Continuous (fun s ↦ evaluateRow x a g (F s)) := by
  exact (continuous_const.mul (hF.comp (continuous_id.prodMk continuous_const))).add
    (integrated_cont hg hs hF)

theorem row_scalar (x : Plane) (a : ℂ) (g u : Plane → ℂ) (c : ℂ) :
    evaluateRow x a g (fun y ↦ c*u y) = c * evaluateRow x a g u := by
  have h : (fun y ↦ g y*(c*u y)) = fun y ↦ c*(g y*u y) := by funext; ring
  rw [evaluateRow,evaluateRow,h,integral_const_mul]
  ring

theorem row_sub (x : Plane) (a : ℂ) {g u v : Plane → ℂ}
    (hg : Continuous g) (hs : HasCompactSupport g) (hu : Continuous u)
    (hv : Continuous v) :
    evaluateRow x a g (u-v) = evaluateRow x a g u - evaluateRow x a g v := by
  simp only [evaluateRow,Pi.sub_apply,mul_sub,
    integral_sub (compact_integrable hg hs hu) (compact_integrable hg hs hv)]
  ring

#print axioms compact_factor
#print axioms compact_integrable
#print axioms integrated_cont
#print axioms row_cont
#print axioms row_scalar
#print axioms row_sub
end Helmholtz.Paper.SmoothRows
end
