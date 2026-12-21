import P1S5EndpointChange
import P1S5BoundaryIBP

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Identify a dense domain of the adjoint of the first boundary
derivative. Only the geometric endpoint Jacobian and the actual
derivative representation of the test functions enter.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1450000

variable {b : ℝ} {G : Test 1 → OutData b} {J : Contrast → InData b}


structure EndpointRows (E : EndpointChange b) (G : Test 1 → OutData b)
    (J : Contrast → InData b) where
  row : Test 1 → ArcPair → ℝ
  regular : ∀ i, ContDiff ℝ 1 (row i)
  outside : ∀ i, tsupport (row i) ⊆ E.region
  trace : ∀ i, ∀ᵐ q ∂incomingMeasure b, J i.val q = row i (E.endpoint q)
  tangent : ∀ i, ∀ᵐ x ∂boundaryMeasure b, G i x = ds (row i) x

variable {E : EndpointChange b}

theorem EndpointRows.test (H : EndpointRows E G J)
    (g : ArcPair → ℝ) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (hs : tsupport g ⊆ openSquare b) :
    ∃ v ∈ adjointTests G J, (v : ArcPair → ℝ) =ᵐ[boundaryMeasure b] g := by
  let : IsFiniteMeasure (boundaryMeasure b) := boundary_finite b
  have hL : MemLp g 2 (boundaryMeasure b) := hg.continuous.memLp_of_hasCompactSupport hk
  have hg' : ContDiff ℝ 1 g := hg.of_le (by norm_cast)
  obtain ⟨k,hk'⟩ := E.pull_test (tangent_cont hg') (tangent_compact hk)
  refine ⟨hL.toLp g,?_,hL.coeFn_toLp⟩
  refine ⟨k,?_⟩
  intro i
  have hvan (x : ArcPair) (hx : x ∉ E.region) : ds g x * H.row i x = 0 := by
    have h : H.row i x = 0 := by
      by_contra h
      exact hx (H.outside i (subset_tsupport _ h))
    rw [h,mul_zero]
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ ((boundary_ibp (H.regular i) hg' hk hs).trans ?_)
  · apply integral_congr_ae
    filter_upwards [H.tangent i,hL.coeFn_toLp] with x hx hy
    rw [Real.inner_apply,hx,hy,mul_comm]
  rw [E.transport (f:=fun x => ds g x * H.row i x) ((tangent_cont hg').measurable.mul (H.regular i).continuous.measurable)
    hvan,← integral_neg]
  apply integral_congr_ae
  filter_upwards [H.trace i,hk'] with q hq hq'
  rw [Real.inner_apply,hq,hq']
  ring

theorem EndpointRows.adjoint (H : EndpointRows E G J) :
    ∃ V : Set (OutData b), Dense V ∧ ∀ g ∈ V, ∃ h : InData b,
      ∀ i : Test 1, inner ℝ (G i) g = inner ℝ (J i.val) h :=
  ⟨adjointTests G J,dense_of_interior H.test,fun _ h => h⟩

#print axioms EndpointRows.test
#print axioms EndpointRows.adjoint
end Helmholtz.Interfaces.RayForms
end
