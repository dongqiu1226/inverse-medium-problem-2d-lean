import CoTimeRows

/-! Paper 4.3–4.6. The uncut remainder pays exactly two row masses. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate ContDiff
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (timeKernel)

variable {h : ℝ} {κ S : Kernel} {A B : Mask} {x y : Plane} {K : Set Plane}
    {U : Evol} {«ω» : ℝ → ℝ}

theorem pair_sub {H : Kernel} (ha : GoodRow h κ A x K) (hb : GoodRow h κ B y K)
    (hs : Continuous (Function.uncurry S)) (hh : Continuous (Function.uncurry H)) :
    sidesAB h κ A B x y (fun w z ↦ S w z - H w z) =
      sidesAB h κ A B x y S - sidesAB h κ A B x y H := by
  have hl (z : Plane) : leftTest h κ A x (fun w ↦ S w z-H w z) =
      leftTest h κ A x (fun w ↦ S w z) - leftTest h κ A x (fun w ↦ H w z) :=
    row_sub x (A.1 x:ℂ) (u:=fun w ↦ S w z) (v:=fun w ↦ H w z) ha.2.1 ha.2.2.1
      (hs.comp (continuous_id.prodMk continuous_const))
      (hh.comp (continuous_id.prodMk continuous_const))
  unfold sidesAB
  simp_rw [hl]
  exact row_sub y (B.1 y:ℂ) (g:=fun z ↦ conj (left h κ B.2 y z))
    hb.2.1.star (conj_compact hb.2.2.1) (left_continuous ha hs) (left_continuous ha hh)

theorem pair_scalar (h : ℝ) (κ : Kernel) (A B : Mask) (x y : Plane)
    (c : ℂ) (S : Kernel) :
    sidesAB h κ A B x y (fun w z ↦ c*S w z) = c*sidesAB h κ A B x y S := by
  simp only [sidesAB,leftTest_mul,rightTest_mul]

theorem window_sides (ha : GoodRow h κ A x K) (hb : GoodRow h κ B y K)
    (hu : kernelCont U) (hw : Continuous «ω») (hc : HasCompactSupport «ω»)
    (hs : Continuous (Function.uncurry S)) {D E : ℝ} {c : ℂ}
    (hd : 0 ≤ D) (he : ∀ w ∈ K, ∀ z ∈ K, ‖c*S w z - timeKernel h «ω» U E w z‖ ≤ D) :
    ‖c*sidesAB h κ A B x y S - timeKernel h «ω» (localizedAB h κ A B U) E x y‖ ≤
      rowCost h κ A x * rowCost h κ B y * D := by
  have hcs : Continuous (Function.uncurry (fun w z ↦ c*S w z)) := continuous_const.mul hs
  have htime := integrated_kernel h E hu hw hc
  have hbound := sides_bound (S:=fun w z ↦ c*S w z - timeKernel h «ω» U E w z)
    ha hb (hcs.sub htime) hd he
  rw [pair_sub ha hb hcs htime,pair_scalar,time_window_commutes ha hb hu hw hc] at hbound
  exact hbound

#print axioms pair_sub
#print axioms pair_scalar
#print axioms window_sides
end Helmholtz.Paper.SmoothRows
end
