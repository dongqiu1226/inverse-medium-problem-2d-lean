import P1S5EndpointRows
import P1S5JacobiIntegrand

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Describe differentiation at fixed outgoing endpoint by bounded
Jacobi coefficients. This contains no estimate on any function space.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel
open MeasureTheory Set Metric Filter FourierTransform
open scoped Topology ContDiff
set_option maxHeartbeats 1700000

variable {f g : Plane → ℝ} {v w : Contrast} {U V : State}

variable {b T c : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes} {Q : Entry}
variable {E : EndpointChange b} {G : Test 1 → OutData b} {J : Contrast → InData b}

structure EndpointVariation (E : EndpointChange b) (G : Test 1 → OutData b)
    (J : Contrast → InData b) (n : Medium) (u : Rays) (τ : ExitTimes) where
  rows : EndpointRows E G J
  coeff : RayCoeffs
  M : ℝ
  pos : 0 < M
  bound : ∀ᵐ q ∂incomingMeasure b, BoundedCoeffs coeff τ n q M
  formula : ∀ i : Test 1, ∀ f : Plane → ℝ, TestSource f i.val →
    ∀ᵐ q ∂incomingMeasure b,
      IntegrableOn (jacobiIntegrand n u coeff f q) (Icc 0 (τ n q)) ∧
      ds (rows.row i) (E.endpoint q) =
        ∫ t in Icc 0 (τ n q), jacobiIntegrand n u coeff f q t

def rowChange (H : EndpointRows E G J) (i j : Test 1) (x : ArcPair) :=
  ds (H.row i) x - ds (H.row j) x

theorem EndpointRows.change_energy (H : EndpointRows E G J) (i j : Test 1) :
    ‖G i - G j‖^2 =
      ∫ q, E.weight q * rowChange H i j (E.endpoint q) ^ 2 ∂incomingMeasure b := by
  have hm : Measurable (fun x => rowChange H i j x ^ 2) :=
    (((tangent_cont (H.regular i)).sub (tangent_cont (H.regular j))).pow 2).measurable
  have hz (x : ArcPair) (hx : x ∉ E.region) (k : Test 1) : ds (H.row k) x = 0 := by
    by_contra h
    exact hx (H.outside k (tangent_support _ (subset_tsupport _ h)))
  refine Eq.trans ?_ (E.transport hm (fun x hx => by simp [rowChange,hz x hx]))
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (G i) (G j),H.tangent i,H.tangent j] with x hx hy hz'
  rw [Real.inner_apply,hx,Pi.sub_apply,hy,hz',rowChange,pow_two]

theorem EndpointVariation.difference (H : EndpointVariation E G J n u τ)
    {i j : Test 1} (hf : TestSource f i.val) (hg : TestSource g j.val) :
    ∀ᵐ q ∂incomingMeasure b,
      IntegrableOn (jacobiIntegrand n u H.coeff (f-g) q) (Icc 0 (τ n q)) ∧
      rowChange H.rows i j (E.endpoint q) =
        ∫ t in Icc 0 (τ n q), jacobiIntegrand n u H.coeff (f-g) q t := by
  filter_upwards [H.formula i _ hf,H.formula j _ hg] with q hi hj
  rw [jacobi_sub hf hg]
  refine ⟨hi.1.sub hj.1,?_⟩
  simp only [rowChange,hi.2,hj.2,Pi.sub_apply,integral_sub hi.1 hj.1]

#print axioms EndpointRows.change_energy
#print axioms EndpointVariation.difference
end Helmholtz.Interfaces.RayForms
end
