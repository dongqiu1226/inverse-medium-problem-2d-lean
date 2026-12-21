import HourFReadout
import WFC2NextKernel

/-! The weak derivative of a compact multiple, tested against the
positive exponential. The inner product conjugates the first factor. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits

def carrierWave (h : ℝ) (ξ z : ℂ) :=
  Complex.exp (((inner ℝ z ξ / h : ℝ) : ℂ) * Complex.I)

theorem carrier_smooth (h : ℝ) (ξ : ℂ) : ContDiff ℝ ∞ (carrierWave h ξ) := by
  have hd : ContDiff ℝ ∞ (fun z : ℂ => inner ℝ z ξ / h) :=
    (contDiff_id.inner ℝ contDiff_const).div_const h
  exact ((Complex.ofRealCLM.contDiff.comp hd).mul (contDiff_const (c := Complex.I))).cexp

theorem carrier_diff (h : ℝ) (ξ e z : ℂ) :
    diff e (carrierWave h ξ) z =
      carrierWave h ξ z * (((inner ℝ e ξ / h : ℝ):ℂ)*Complex.I) := by
  have hs : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add z
  have hd : HasDerivAt (fun t : ℝ => inner ℝ (z+t • e) ξ) (inner ℝ e ξ) 0 := by
    simpa only [one_mul,inner_add_left,real_inner_smul_left] using!
      ((hasDerivAt_id' (0:ℝ)).mul_const (inner ℝ e ξ)).const_add (inner ℝ z ξ)
  have he := (((hd.div_const h).ofReal_comp).mul_const Complex.I).cexp
  have hw := (((carrier_smooth h ξ).differentiable (by simp) (z+(0:ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hs)
  simpa only [diff,carrierWave,zero_smul,add_zero] using! hw.unique he

variable {φ : C(ℂ,ℝ)} {D : Set ℂ} {u a : Waves area} {e : ℂ}

theorem sample_spatial (h : ℝ) (ξ : ℂ) (φ : C(ℂ,ℝ)) (u : Waves area) :
    sample 1 h ξ (spatial φ u) = sample φ h ξ u := by
  rw [sample,sample,← adjoint_inner_left,spatial_self]
  have he : spatial φ (embed area (probe 1 h ξ)) = embed area (probe φ h ξ) := by
    rw [spatial,pointwise_embed]
    congr 1
    ext x
    simp [probe,value]
  rw [he]

theorem gradient_sample (hd : closure D ⊆ Metric.ball (0:ℂ) 4)
    (ha : DerivativeOn D u a e) (hs : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ D)
    (h : ℝ) (ξ : ℂ) :
    sample 1 h ξ (gradTerm φ hs u a e) =
      (((inner ℝ e ξ / h : ℝ):ℂ)*Complex.I)*sample φ h ξ u := by
  let f := cplx φ * carrierWave h ξ
  have hf : ContDiff ℝ ∞ f := (cplx_smooth hs).mul (carrier_smooth _ _)
  have hf' : tsupport f ⊆ D := by
    apply Subset.trans _ ht
    apply closure_mono
    intro z hz
    exact fun hh => hz (by simp [f,cplx,show φ z = 0 from hh])
  let v : CompactTest := ⟨⟨f,hf.continuous⟩,hf,by
    intro z hz
    by_contra hne
    have hx := hd (subset_closure (hf' (subset_tsupport f hne)))
    rw [Metric.mem_ball,dist_zero_right] at hx
    linarith⟩
  let c := ((inner ℝ e ξ / h : ℝ):ℂ)*Complex.I
  have ht' : testDiff v e = embed area (probe (derivCut φ hs e) h ξ) +
      c • embed area (probe φ h ξ) := by
    rw [testDiff,← map_smul,← map_add]
    congr 1
    apply ContinuousMap.ext
    intro x
    change diff e (cplx φ * carrierWave h ξ) (coordinates x) = _
    rw [diff_mul e (cplx_smooth hs) (carrier_smooth h ξ),diff_cplx hs]
    simp only [Pi.add_apply,Pi.mul_apply,carrier_diff,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,smul_eq_mul,probe,ContinuousMap.coe_mk,cplx,carrierWave,c]
    ring
  have hh := ha v hf'
  change sample φ h ξ a = -inner ℂ (testDiff v e) u at hh
  rw [ht',inner_add_left,inner_smul_left] at hh
  rw [gradTerm,show sample 1 h ξ (spatial φ a + spatial (derivCut φ hs e) u) =
      sample 1 h ξ (spatial φ a) + sample 1 h ξ (spatial (derivCut φ hs e) u)
      from inner_add_right _ _ _,sample_spatial,sample_spatial,hh]
  simp only [sample,c,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
