import P1S5Cylinder

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Construct the derivative in the prescribed L² data space and
derive all coefficient bounds from compactness of the cylinder.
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

theorem arc_cont {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L : ArcPair × ℝ → X} (h : ContDiff ℝ 1 L) :
    Continuous (dArc L) :=
  (h.continuous_fderiv (by norm_num)).clm_apply continuous_const

def Cylinder.factorSize (H : Cylinder) (n : Medium) (p : ArcPair × ℝ) :=
  H.factors n p 0 ^ 2 + H.factors n p 1 ^ 2 + H.factors n p 2 ^ 2

theorem Cylinder.factor_cont (H : Cylinder) (n : Medium) :
    Continuous (H.factorSize n) := by
  have ha := n.cont.comp H.position.continuous
  have hw := ha.mul H.density.continuous
  have hd (j : Fin 2) : Continuous (fun p => dArc H.P p j) :=
    (PiLp.continuous_apply 2 _ j).comp (arc_cont H.position)
  exact (((ha.mul (arc_cont H.density)).pow 2).add ((hw.mul (hd 0)).pow 2)).add
    ((hw.mul (hd 1)).pow 2)

theorem CylinderChart.control (h : CylinderChart H E n u τ T) :
    ∃ M : ℝ, 0 < M ∧ ∀ᵐ q ∂incomingMeasure b, BoundedCoeffs (H.coeffs E n) τ n q M := by
  obtain ⟨K,hK,hq⟩ := h.compact
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_Icc (a:=0) (b:=T))).exists_bound_of_continuousOn
    (H.factor_cont n).continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [hq,h.flight] with q hx ht
  intro t h₀
  have he := hC (E.endpoint q,t) ⟨hx,h₀.1,h₀.2.trans ht.1⟩
  rw [Real.norm_eq_abs] at he
  exact (le_abs_self _).trans (he.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

theorem row_mem {g : ArcPair → ℝ} (hg : Continuous g) (b : ℝ) :
    MemLp g 2 (boundaryMeasure b) := by
  let L := 2*Real.pi*b
  let : IsFiniteMeasure (boundaryMeasure b) := boundary_finite b
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=0) (b:=L)).prod (isCompact_Icc (a:=0) (b:=L))).exists_bound_of_continuousOn
    hg.continuousOn
  apply (memLp_const C).mono' hg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with x hx
  exact hC x ⟨Ico_subset_Icc_self hx.1,Ico_subset_Icc_self hx.2⟩

def Cylinder.tangentData (H : Cylinder) (b T : ℝ) (i : Test 1) : OutData b :=
  (row_mem (tangent_cont (H.row_regular T i)) b).toLp _

theorem Cylinder.tangent_ae (H : Cylinder) (b T : ℝ) (i : Test 1) :
    ∀ᵐ x ∂boundaryMeasure b, H.tangentData b T i x = ds (H.row T i) x :=
  (row_mem (tangent_cont (H.row_regular T i)) b).coeFn_toLp

theorem CylinderChart.outside (h : CylinderChart H E n u τ T) (i : Test 1) :
    tsupport (H.row T i) ⊆ E.region := by
  intro z hz
  by_contra hn
  have he : H.row T i =ᶠ[𝓝 z] 0 := by
    filter_upwards [h.away z hn] with y hy
    change (∫ t in Icc 0 T, H.integrand (testRep i) (y,t)) = 0
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (H.silent_zero (testRep_spec i) (hy t ht)).1
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hz

#print axioms arc_cont
#print axioms Cylinder.factor_cont
#print axioms CylinderChart.control
#print axioms row_mem
#print axioms Cylinder.tangent_ae
#print axioms CylinderChart.outside
end Helmholtz.Interfaces.RayForms
end
