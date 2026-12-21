import HourBGeometry

/-! Transfer the derivative of the actual smoothed field to the Green
kernel. Each flux is computed using a fixed Cartesian direction, with
the corresponding derivative of χ serving as the compact test. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Paper.WKB
open MeasureTheory Set Metric Filter
open scoped Real ContDiff Topology
set_option maxHeartbeats 2300000

variable {χ : ScalarField} {L : ℝ} {g v : Amplitude} {S K : Set Plane} {z : Plane}

def active (χ : ScalarField) := tsupport (fderiv ℝ χ)

theorem ReceiverCut.active_compact (h : ReceiverCut χ L) : IsCompact (active χ) := by
  refine (isCompact_closedBall (0:Plane) 7).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! hh
  exact hx (by rw [(h.localZero hh).fderiv_eq]; simp)

theorem inactive (hz : z ∉ active χ) :
    fderiv ℝ χ z = 0 ∧ fderiv ℝ (fderiv ℝ χ) z = 0 := by
  have he : fderiv ℝ χ =ᶠ[𝓝 z] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  exact ⟨he.eq_of_nhds,by rw [he.fderiv_eq]; simp⟩

theorem inactive_term (hz : z ∉ active χ) (v : Amplitude) : outerTerm χ v z = 0 := by
  obtain ⟨h₁,h₂⟩ := inactive hz
  simp [outerTerm,laplace,crossDerivative,dirOne,h₁,h₂]

def testCut (χ : ScalarField) (i : Fin 2) : Amplitude :=
  asComplex (fun z ↦ dirOne χ z i)

theorem cut_support (χ : ScalarField) (i : Fin 2) :
    tsupport (testCut χ i) ⊆ active χ := by
  apply closure_mono
  intro z hz he
  exact hz (by simp [testCut,asComplex,dirOne,show fderiv ℝ χ z = 0 from he])

theorem cut_regular (h : ContDiff ℝ 2 χ) (i : Fin 2) :
    ContDiff ℝ 1 (testCut χ i) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ χ) := h.fderiv_right (by norm_num)
  exact Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)

theorem cut_derivative (h : ContDiff ℝ 2 χ) (i : Fin 2) (z : Plane) :
    alongY (axis i) (testCut χ i) z = ((dirTwo χ z i : ℝ) : ℂ) := by
  have hd := (h.fderiv_right (m:=1) (by norm_num)).differentiable (by simp) z
  erw [testCut,complex_along _ _ _ (hd.clm_apply (differentiableAt_const (basisVec i)))]
  unfold transport axis dirTwo
  rw [fderiv_clm_apply hd (differentiableAt_const (basisVec i))]
  simp

def flux (χ : ScalarField) (g : Amplitude) (i : Fin 2) : Amplitude := fun z ↦
  alongY (axis i) g z * testCut χ i z + g z * alongY (axis i) (testCut χ i) z

theorem flux_zero (hD : DivergenceRule) (h : ReceiverCut χ L)
    (ho : IsOpen S) (hs : active χ ⊆ S) (hg : ContDiffOn ℝ 1 g S) (i : Fin 2) :
    Integrable (flux χ g i) ∧ (∫ z in S, flux χ g i z) = 0 := by
  have hc := cut_regular h.smooth i
  have hd : ContinuousOn (alongY (axis i) g) S := by
    intro x hx
    have he : ContDiffAt ℝ 1 g x := (hg x hx).contDiffAt (ho.mem_nhds hx)
    have hj : ContDiffAt ℝ 0 (fderiv ℝ g) x := he.fderiv_right (by simp)
    exact (hj.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have he : Continuous (alongY (axis i) (testCut χ i)) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₁ : Integrable (fun z ↦ alongY (axis i) g z * testCut χ i z) :=
    active_integrable ho h.active_compact hs (hd.mul hc.continuous.continuousOn)
      (by intro z hz; simp [testCut,asComplex,dirOne,(inactive hz).1])
  have h₂ : Integrable (fun z ↦ g z * alongY (axis i) (testCut χ i) z) :=
    active_integrable ho h.active_compact hs (hg.continuousOn.mul he.continuousOn)
      (by intro z hz; simp [cut_derivative h.smooth,dirTwo,(inactive hz).2])
  have hu : HasCompactSupport (testCut χ i) :=
    h.active_compact.of_isClosed_subset (isClosed_tsupport _) (cut_support χ i)
  have hr := hD S ho (axis i) contDiffOn_const g (testCut χ i) hg hc hu
    ((cut_support χ i).trans hs)
  have hv (z : Plane) : divergence (axis i) z = 0 := by unfold divergence axis; simp
  simp only [hv,Complex.ofReal_zero,zero_mul,add_zero] at hr
  refine ⟨h₁.add h₂,?_⟩
  unfold flux
  rw [integral_add h₁.restrict h₂.restrict,hr,neg_add_cancel]

theorem flux_identity (h : ContDiff ℝ 2 χ)
    (hg : DifferentiableAt ℝ g z) (hv : DifferentiableAt ℝ v z) :
    g z * outerTerm χ v z = -(v z * outerTerm χ g z) -
      2 * (flux χ (g*v) 0 z + flux χ (g*v) 1 z) := by
  simp only [flux,along_product _ hg hv,cut_derivative h,Pi.mul_apply,
    outerTerm,crossDerivative,Fin.sum_univ_two,laplace,Complex.ofReal_add]
  unfold testCut asComplex alongY axis dirOne dirTwo
  ring

theorem transfer_commutator (hD : DivergenceRule) (h : ReceiverCut χ L)
    (ho : IsOpen S) (hs : active χ ⊆ S)
    (hg : ContDiffOn ℝ 1 g S) (hv : ContDiffOn ℝ 1 v S)
    (hi : IntegrableOn (fun z ↦ -(v z*outerTerm χ g z)) S) :
    (∫ z, g z*outerTerm χ v z) = ∫ z in S, -(v z*outerTerm χ g z) := by
  have he (z : Plane) (hz : z ∉ S) : g z*outerTerm χ v z = 0 := by
    rw [inactive_term (fun ha ↦ hz (hs ha)) v,mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  obtain ⟨i₀,e₀⟩ := flux_zero hD h ho hs (hg.mul hv) 0
  obtain ⟨i₁,e₁⟩ := flux_zero hD h ho hs (hg.mul hv) 1
  calc
    _ = ∫ z in S, -(v z*outerTerm χ g z) -
        2 * (flux χ (g*v) 0 z + flux χ (g*v) 1 z) := by
      apply setIntegral_congr_fun ho.measurableSet
      intro z hz
      exact flux_identity h.smooth
        ((hg z hz).contDiffAt (ho.mem_nhds hz) |>.differentiableAt one_ne_zero)
        ((hv z hz).contDiffAt (ho.mem_nhds hz) |>.differentiableAt one_ne_zero)
    _ = _ := by
      erw [integral_sub hi (((i₀.add i₁).restrict).const_mul 2),integral_const_mul,
        integral_add i₀.restrict i₁.restrict,e₀,e₁]
      ring

#print axioms transfer_commutator
end Helmholtz.Simple.Upper.Defect
end
