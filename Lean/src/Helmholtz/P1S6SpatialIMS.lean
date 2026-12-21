import Helmholtz.P1S6WeakResolvent

/-! Lemma 6.2, lines 2310–2332. Class C. Physical multiplication by a real spatial test and its coordinate derivatives. A larger bump captures both derivative terms exactly. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


variable {φ : C(ℂ,ℝ)} {ρ r : ℝ} {x : ℂ}

def value (φ : C(ℂ,ℝ)) : C(Disk,ℂ) :=
  ⟨fun z => (φ (coordinates z) : ℂ),by fun_prop⟩

def spatial (φ : C(ℂ,ℝ)) := pointwise area (value φ)

def derivCut (φ : C(ℂ,ℝ)) (hs : ContDiff ℝ ∞ φ) (e : ℂ) : C(ℂ,ℝ) :=
  ⟨fun z => fderiv ℝ φ z e,((hs.fderiv_right (m:=∞) le_rfl).clm_apply contDiff_const).continuous⟩

theorem spatial_self (φ : C(ℂ,ℝ)) : (spatial φ)† = spatial φ :=
  pointwise_symm area _ (fun _ => Complex.conj_ofReal _)

theorem spatial_zero {D : Set ℂ} (hc : tsupport φ ⊆ D) {v : Waves area}
    (hv : ∀ᵐ z ∂area, coordinates z ∈ D → v z = 0) : spatial φ v = 0 := by
  apply Lp.ext
  filter_upwards [pointwise_ae area (value φ) v,hv,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=area)]
    with z hz he hh
  unfold spatial
  rw [hz,hh]
  by_cases h : φ (coordinates z) = 0
  · simp [value,h]
  rw [he (hc (subset_tsupport _ h)),mul_zero,Pi.zero_apply]

theorem gradient_cut (hs : ContDiff ℝ ∞ φ)
    (hc : tsupport φ ⊆ Metric.closedBall x ρ) {ψ : C(ℂ,ℝ)}
    (hψ : ∀ z ∈ Metric.closedBall x ρ, ψ z = 1) (e : ℂ) (v : Waves area) :
    spatial (derivCut φ hs e) (spatial ψ v) = spatial (derivCut φ hs e) v := by
  let q := value (derivCut φ hs e)
  apply Lp.ext
  filter_upwards [pointwise_ae area q (spatial ψ v),pointwise_ae area q v,
    pointwise_ae area (value ψ) v] with z hz hr hw
  change (pointwise area q (spatial ψ v)) z = (pointwise area q v) z
  change (spatial ψ v) z = value ψ z * v z at hw
  rw [hz,hr,hw]
  by_cases hh : coordinates z ∈ tsupport φ
  · have he : value ψ z = 1 := by simp [value,hψ _ (hc hh)]
    rw [he,one_mul]
  have he : fderiv ℝ φ (coordinates z) = 0 :=
    ((hasFDerivAt_const (0:ℝ) (coordinates z)).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hh)).fderiv
  have hz' : q z = 0 := by
    change ((fderiv ℝ φ (coordinates z) e):ℂ) = _
    rw [he]
    simp
  rw [hz',zero_mul,zero_mul]

theorem bigger_bump (hp : 0 < ρ) (hr : ρ < r) (x : ℂ) :
    ∃ ψ : C(ℂ,ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Metric.closedBall x ((ρ+r)/2) ∧
      ∀ z ∈ Metric.closedBall x ρ, ψ z = 1 := by
  let b : ContDiffBump x := ⟨ρ,(ρ+r)/2,hp,by linarith⟩
  refine ⟨⟨b,b.continuous⟩,b.contDiff,b.hasCompactSupport,?_,fun _ hz => b.one_of_mem_closedBall hz⟩
  change tsupport b ⊆ _
  rw [tsupport,b.support_eq]
  exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall


#print axioms value
#print axioms spatial
#print axioms derivCut
#print axioms spatial_self
#print axioms spatial_zero
#print axioms gradient_cut
#print axioms bigger_bump
end Cone
end Helmholtz.Instability.P1HS

