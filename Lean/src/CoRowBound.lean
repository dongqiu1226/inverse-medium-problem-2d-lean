import CoCompactTest

/-! Paper 4.2 and 4.3. The two distinct cutoffs cost a product of
row masses, uniformly for every point inside the output disks. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate ContDiff
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (timeKernel)

variable {h D : ℝ} {κ S : Kernel} {A B : Mask} {x y : Plane} {K : Set Plane}

theorem eval_bound {g u : Plane → ℂ} (a : ℂ) (hx : x ∈ K)
    (hg : Continuous g) (hs : HasCompactSupport g) (ho : ∀ z ∉ K, g z = 0)
    (hu : Continuous u) (hd : 0 ≤ D) (he : ∀ z ∈ K, ‖u z‖ ≤ D) :
    ‖evaluateRow x a g u‖ ≤ (‖a‖+∫ z : Plane, ‖g z‖)*D := by
  unfold evaluateRow
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,add_mul,← integral_mul_const]
  refine add_le_add (mul_le_mul_of_nonneg_left (he _ hx) (norm_nonneg _)) ?_
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (compact_integrable hg hs hu).norm
    ((hg.integrable_of_hasCompactSupport hs).norm.mul_const _)
  intro z
  by_cases hz : z ∈ K
  · dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (he z hz) (norm_nonneg _)
  simp [ho z hz]

theorem left_bound (ha : GoodRow h κ A x K) (u : Plane → ℂ) (hu : Continuous u)
    (hd : 0 ≤ D) (he : ∀ z ∈ K, ‖u z‖ ≤ D) :
    ‖leftTest h κ A x u‖ ≤ rowCost h κ A x * D := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,rowCost,leftTest] using!
    eval_bound (A.1 x:ℂ) ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 hu hd he

theorem conj_compact {g : Plane → ℂ} (hs : HasCompactSupport g) :
    HasCompactSupport (fun z ↦ conj (g z)) := by
  apply IsCompact.of_isClosed_subset hs (isClosed_tsupport _)
  apply closure_mono
  intro z hz he
  exact hz (by simp [show g z = 0 from he])

theorem right_bound (hb : GoodRow h κ B y K) (u : Plane → ℂ) (hu : Continuous u)
    (hd : 0 ≤ D) (he : ∀ z ∈ K, ‖u z‖ ≤ D) :
    ‖rightTest h κ B y u‖ ≤ rowCost h κ B y * D := by
  have hc : Continuous (fun z ↦ conj (left h κ B.2 y z)) := hb.2.1.star
  have ho : ∀ z ∉ K, conj (left h κ B.2 y z) = 0 := fun z hz ↦ by
    rw [hb.2.2.2 _ hz,map_zero]
  simpa only [Complex.norm_real,Real.norm_eq_abs,rowCost,rightTest,RCLike.norm_conj] using!
    eval_bound (B.1 y:ℂ) hb.1 hc (conj_compact hb.2.2.1) ho hu hd he

theorem left_continuous (ha : GoodRow h κ A x K) (hs : Continuous (Function.uncurry S)) :
    Continuous (fun z ↦ leftTest h κ A x (fun w ↦ S w z)) :=
  row_cont (F:=fun z w ↦ S w z) x _ ha.2.1 ha.2.2.1 (hs.comp continuous_swap)

theorem sides_bound (ha : GoodRow h κ A x K) (hb : GoodRow h κ B y K)
    (hs : Continuous (Function.uncurry S)) (hd : 0 ≤ D)
    (he : ∀ w ∈ K, ∀ z ∈ K, ‖S w z‖ ≤ D) :
    ‖sidesAB h κ A B x y S‖ ≤ rowCost h κ A x * rowCost h κ B y * D := by
  rw [mul_comm (rowCost h κ A x),mul_assoc]
  apply right_bound hb _ (left_continuous ha hs) (mul_nonneg (rowCost_nonneg _ _ _ _) hd)
  intro z hz
  exact left_bound ha _ (hs.comp (continuous_id.prodMk continuous_const)) hd
    (fun w hw ↦ he w hw z hz)

#print axioms eval_bound
#print axioms left_bound
#print axioms conj_compact
#print axioms right_bound
#print axioms left_continuous
#print axioms sides_bound
end Helmholtz.Paper.SmoothRows
end
