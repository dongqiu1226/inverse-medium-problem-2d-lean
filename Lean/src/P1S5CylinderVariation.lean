import P1S5CylinderBounds
import P1S5CylinderValues

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Construct both the incoming test representation and its endpoint
derivative from the pointwise geometry. No assertion about a family
of test functions is assumed in the cylinder chart.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
variable {b T : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes}
  {f g : Plane → ℝ} {v : Contrast} {E : EndpointChange b} {F : ArcPair × ℝ → ℝ}
variable {H : Cylinder}

variable {Q : Entry} {R : ℝ}

theorem CylinderChart.trace (h : CylinderChart H E n u τ T)
    (ha : FlightArea n b R u τ Q) (i : Test 1) :
    ∀ᵐ q ∂incomingMeasure b, opticalJ b u τ n i.val q = H.row T i (E.endpoint q) := by
  have hf := testRep_spec i
  filter_upwards [h.values hf,ha.optical_rep i.val hf.regular.continuous.measurable
    hf.represents.symm] with q hq he
  have hi : IntegrableOn (fun t => H.integrand (testRep i) (E.endpoint q,t)) (Icc 0 T) :=
    ((H.regular hf).continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  exact he.2.trans (cylinder_integral hq.1 hi (fun t ht => (hq.2 t ht).1)).2.symm

theorem CylinderChart.jacobi (h : CylinderChart H E n u τ T)
    {i : Test 1} (hf : TestSource f i.val) :
    ∀ᵐ q ∂incomingMeasure b,
      IntegrableOn (jacobiIntegrand n u (H.coeffs E n) f q) (Icc 0 (τ n q)) ∧
      ds (H.row T i) (E.endpoint q) =
        ∫ t in Icc 0 (τ n q), jacobiIntegrand n u (H.coeffs E n) f q t := by
  filter_upwards [h.values hf] with q hq
  have hi : IntegrableOn (fun t => dArc (H.integrand f) (E.endpoint q,t)) (Icc 0 T) :=
    ((arc_cont (H.regular hf)).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  rw [Cylinder.row,(testRep_spec i).unique hf,time_slope (H.regular hf)]
  exact cylinder_integral hq.1 hi (fun t ht => (hq.2 t ht).2)

theorem CylinderChart.variation (h : CylinderChart H E n u τ T)
    (ha : FlightArea n b R u τ Q) :
    Nonempty (EndpointVariation E (H.tangentData b T) (opticalJ b u τ n) n u τ) := by
  obtain ⟨M,hM,hb⟩ := h.control
  exact ⟨⟨⟨H.row T,H.row_regular T,h.outside,h.trace ha,H.tangent_ae b T⟩,
    H.coeffs E n,M,hM,hb,fun _ _ hf => h.jacobi hf⟩⟩

#print axioms CylinderChart.trace
#print axioms CylinderChart.jacobi
#print axioms CylinderChart.variation
end Helmholtz.Interfaces.RayForms
end
