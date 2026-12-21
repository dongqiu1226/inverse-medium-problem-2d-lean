import CoWKBFreeTail
import TravelJet
import PlanarTests

/-! The compact divergence formula in the WKB argument follows by
applying one-dimensional translation invariance to the two Cartesian
components. Only the compact test, not the vector field or phase, has
to be defined smoothly across the edge of the open set. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.BTwo (inner_basis eval_two)
open Helmholtz.Paper.WKB
open Helmholtz.WaveWindow.FirstWave.PlanarTests (line_deriv integral_direction_zero dir)
open MeasureTheory Set Metric Filter
open scoped Real ContDiff Topology
set_option maxHeartbeats 2700000

variable {f g : Amplitude} {V : Velocity} {S : Set Plane} {z : Plane}

theorem active_integrable {K : Set Plane} (ho : IsOpen S) (hk : IsCompact K) (hs : K ⊆ S)
    (hc : ContinuousOn g S) (hz : ∀ z, z ∉ K → g z = 0) : Integrable g := by
  have hu : HasCompactSupport g := hk.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ Classical.byContradiction fun h ↦ hx (hz x h)) hk.isClosed)
  apply Continuous.integrable_of_hasCompactSupport _ hu
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ K
  · exact (hc x (hs hx)).continuousAt (ho.mem_nhds (hs hx))
  refine (show ContinuousAt (fun _ : Plane ↦ (0:ℂ)) x from continuousAt_const).congr_of_eventuallyEq ?_
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact hz y hy

def axis (i : Fin 2) : Velocity := fun _ ↦ basisVec i
def component (i : Fin 2) (V : Velocity) : Amplitude :=
  Complex.ofRealCLM ∘ ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ) ∘ V)

def current (i : Fin 2) (V : Velocity) (g f : Amplitude) :=
  component i V * (g*f)

theorem current_support (i : Fin 2) (V : Velocity) (g f : Amplitude) :
    tsupport (current i V g f) ⊆ tsupport f :=
  (support_factor _ _).trans (support_factor _ _)

theorem current_regular (ho : IsOpen S) (hv : ContDiffOn ℝ 1 V S)
    (hg : ContDiffOn ℝ 1 g S) (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ S)
    (i : Fin 2) : ContDiff ℝ 1 (current i V g f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ S
  · have hp : ContDiffAt ℝ 1 (component i V) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.contDiffAt.comp z
          ((hv z hz).contDiffAt (ho.mem_nhds hz)))
    exact hp.mul (((hg z hz).contDiffAt (ho.mem_nhds hz)).mul hf.contDiffAt)
  have hu : z ∉ tsupport (current i V g f) := fun h ↦ hz (hs (current_support i V g f h))
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hu)

theorem current_component (i : Fin 2) (hv : DifferentiableAt ℝ V z)
    (hg : DifferentiableAt ℝ g z) (hf : DifferentiableAt ℝ f z) :
    dir (basisVec i) (current i V g f) z =
      (V z i:ℂ)*(g z * dir (basisVec i) f z + dir (basisVec i) g z * f z) +
      (fderiv ℝ V z (basisVec i) i:ℂ)*(g z*f z) := by
  let P : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := Complex.ofRealCLM.hasFDerivAt.comp z (P.hasFDerivAt.comp z hv.hasFDerivAt)
  have hp : DifferentiableAt ℝ (component i V) z := hd.differentiableAt
  have he : alongY (axis i) (component i V) z = (fderiv ℝ V z (basisVec i) i:ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ (P ∘ V)) z (basisVec i) = _
    rw [hd.fderiv] <;> rfl
  change alongY (axis i) (component i V * (g*f)) z = _
  rw [along_product _ hp (hg.mul hf),along_product _ hg hf,he] <;> rfl

theorem current_sum (hv : DifferentiableAt ℝ V z)
    (hg : DifferentiableAt ℝ g z) (hf : DifferentiableAt ℝ f z) :
    dir (basisVec 0) (current 0 V g f) z + dir (basisVec 1) (current 1 V g f) z =
      alongY V g z*f z + g z*(alongY V f z + (divergence V z:ℂ)*f z) := by
  rw [current_component 0 hv hg hf,current_component 1 hv hg hf,divergence,Fin.sum_univ_two,
    inner_basis,inner_basis,Complex.ofReal_add]
  unfold alongY dir
  rw [eval_two (fderiv ℝ g z) (V z),eval_two (fderiv ℝ f z) (V z)]
  ring

theorem current_zero (ho : IsOpen S) (hv : ContDiffOn ℝ 1 V S)
    (hg : ContDiffOn ℝ 1 g S) (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f)
    (hs : tsupport f ⊆ S) (i : Fin 2) :
    Integrable (dir (basisVec i) (current i V g f)) ∧
      (∫ z in S, dir (basisVec i) (current i V g f) z) = 0 := by
  have hc := current_regular ho hv hg hf hs i
  have hu := current_support i V g f
  have hp : HasCompactSupport (current i V g f) :=
    IsCompact.of_isClosed_subset hk (isClosed_tsupport _) hu
  have hd : Continuous (dir (basisVec i) (current i V g f)) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hb : tsupport (dir (basisVec i) (current i V g f)) ⊆ tsupport f :=
    (tsupport_fderiv_apply_subset ℝ (basisVec i)).trans hu
  have hi : Integrable (dir (basisVec i) (current i V g f)) := hd.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset hk (isClosed_tsupport _) hb)
  refine ⟨hi,?_⟩
  have hz (z : Plane) (h : z ∉ S) : dir (basisVec i) (current i V g f) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h' ↦ h (hs (hb h')))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact integral_direction_zero (basisVec i) (hc.continuous.integrable_of_hasCompactSupport hp)
    hd hi (fun x t ↦ line_deriv (hc.differentiable (by simp)) x (basisVec i) t)

theorem cartesian_divergence : DivergenceRule := by
  intro S ho V hv g f hg hf hk hs
  obtain ⟨h₀,e₀⟩ := current_zero ho hv hg hf hk hs 0
  obtain ⟨h₁,e₁⟩ := current_zero ho hv hg hf hk hs 1
  let a : Amplitude := fun z ↦ alongY V g z * f z
  let b : Amplitude := fun z ↦ g z * (alongY V f z + (divergence V z:ℂ)*f z)
  let d := dir (basisVec 0) (current 0 V g f) + dir (basisVec 1) (current 1 V g f)
  have hd : d =ᵐ[volume.restrict S] a+b := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    exact current_sum (((hv z hz).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
      (((hg z hz).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
      (hf.differentiable (by simp) z)
  have hc : ContinuousOn (alongY V g) S := by
    intro z hz
    have h : ContDiffAt ℝ 0 (fderiv ℝ g) z :=
      ((hg z hz).contDiffAt (ho.mem_nhds hz)).fderiv_right (by simp)
    exact (h.continuousAt.clm_apply ((hv z hz).contDiffAt
      (ho.mem_nhds hz)).continuousAt).continuousWithinAt
  have ha : IntegrableOn a S := by
    apply Integrable.integrableOn
    refine active_integrable ho hk hs (hc.mul hf.continuous.continuousOn) ?_
    intro z hz
    simp [a,image_eq_zero_of_notMem_tsupport hz]
  have hi : IntegrableOn d S := (h₀.add h₁).integrableOn
  have hb : IntegrableOn b S := by
    have h := (hi.congr hd).sub ha
    rwa [add_sub_cancel_left] at h
  have he := integral_congr_ae hd
  change (∫ z in S, dir (basisVec 0) (current 0 V g f) z +
      dir (basisVec 1) (current 1 V g f) z) = ∫ z in S, a z + b z at he
  rw [integral_add h₀.restrict h₁.restrict,e₀,e₁,zero_add,integral_add ha hb] at he
  exact eq_neg_of_add_eq_zero_left he.symm

#print axioms cartesian_divergence
end Helmholtz.Simple.Upper.Defect
end
