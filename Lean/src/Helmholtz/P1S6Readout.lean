import Helmholtz.P1S6Free
import Helmholtz.P1S6Adjoint

/-! Section 6, lines 2281–2295, 2306–2312 and 2489–2508, C. The
free readout is the adjoint incident field with its physical scaling. -/
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def alpha (k : ℝ) :=
  (Real.sqrt (2*π/k):ℂ) * Complex.exp (-(π:ℂ)*Complex.I/4)

def amplitude (k : ℝ) :=
  Complex.exp ((π:ℂ)*Complex.I/4) * ((k^(3/2:ℝ):ℝ):ℂ) / (Real.sqrt (8*π):ℂ)

theorem alpha_abs {k : ℝ} (hk : 0 < k) : ‖alpha k‖ ^ 2 = 2*π/k := by
  rw [alpha,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have he : ‖Complex.exp (-(π:ℂ)*Complex.I/4)‖ = 1 := by
    rw [show -(π:ℂ)*Complex.I/4 = Complex.ofReal (-π/4) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [he,mul_one,Real.sq_sqrt (by positivity)]

theorem prefactor {k : ℝ} (hk : 0 < k) :
    Real.sqrt (2*π/k)*k^2/(4*π) = k^(3/2:ℝ) / Real.sqrt (8*π) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),div_pow,
    Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast hk.le]
  norm_num
  field_simp
  ring

theorem alpha_amplitude {k : ℝ} (hk : 0 < k) :
    alpha k * ((k:ℂ)^2 * gamma) = amplitude k := by
  have h : Complex.exp (-(π:ℂ)*Complex.I/4) * Complex.I =
      Complex.exp ((π:ℂ)*Complex.I/4) := by
    nth_rw 2 [← Complex.exp_pi_div_two_mul_I]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hh := congrArg Complex.ofReal (prefactor hk)
  push_cast at hh
  rw [amplitude,mul_div_assoc,← hh,← h,alpha,gamma]
  ring

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ] (p : C(Ω,ℂ)) (k : ℝ)

theorem incident_adjoint (v : Waves μ) :
    (((incident μ p k)†) v : Angle → ℂ) =ᵐ[arc]
      fun t => ∫ x, conj (planePhase k (p x) t) * v x ∂μ := by
  let K := (planeRows k).comp p
  have he : incident μ p k = rect μ arc K := rfl
  rw [he,rect_adjoint]
  exact rect_ae arc μ (transposeKernel K) v

theorem readout_ae {ι : Type*} (b : HilbertBasis ι ℂ (Waves arc)) (hk : 0 < k)
    {I v : Columns ι (Waves μ)} (hI : includeHS b I = incident μ p k)
    {pair : Columns ι (Waves μ) →L[ℝ] Columns ι (Waves μ) →L[ℝ] Columns ι (Waves arc)}
    (hp : ∀ x y, includeHS b (pair x y) = gamma • ((includeHS b x)† ∘L includeHS b y))
    (g : Waves arc) :
    (alpha k • (includeHS b ((k^2:ℝ) • pair I v) g) : Waves arc) =ᵐ[arc]
      fun t => amplitude k * ∫ x, conj (planePhase k (p x) t) * (includeHS b v g) x ∂μ := by
  rw [map_smul,hp,hI,smul_apply,smul_apply,comp_apply]
  let w := ((incident μ p k)†) (includeHS b v g)
  have h₁ : ((k^2:ℝ):ℂ) • (gamma • w) = (k^2:ℝ) • (gamma • w) := Complex.coe_smul _ _
  have h₂ : alpha k • ((k^2:ℝ) • (gamma • w)) = amplitude k • w := by
    rw [← h₁,Complex.ofReal_pow,smul_smul,smul_smul,mul_assoc,alpha_amplitude hk]
  change (alpha k • ((k^2:ℝ) • (gamma • w)) : Waves arc) =ᵐ[arc] _
  rw [h₂]
  filter_upwards [Lp.coeFn_smul (amplitude k) w,incident_adjoint μ p k (includeHS b v g)] with t ht he
  exact ht.trans (congrArg (fun c => amplitude k * c) he)

theorem source_identity {ι : Type*} (b : HilbertBasis ι ℂ (Waves arc)) (hk : 0 < k)
    {I v : Columns ι (Waves μ)} (hI : includeHS b I = incident μ p k)
    {pair : Columns ι (Waves μ) →L[ℝ] Columns ι (Waves μ) →L[ℝ] Columns ι (Waves arc)}
    (hp : ∀ x y, includeHS b (pair x y) = gamma • ((includeHS b x)† ∘L includeHS b y))
    {S : Waves arc →L[ℂ] Waves arc}
    (hS : ∀ g, (alpha k • ((S - 1) g) : Waves arc) =ᵐ[arc]
      fun t => amplitude k * ∫ x, conj (planePhase k (p x) t) * (includeHS b v g) x ∂μ) :
    S = 1 + includeHS b ((k^2:ℝ) • pair I v) := by
  have hα : alpha k ≠ 0 := by
    intro h
    have e := alpha_abs hk
    rw [h,norm_zero,zero_pow (by norm_num)] at e
    exact (by positivity : 0 < 2*π/k).ne e
  rw [add_comm,← sub_eq_iff_eq_add]
  apply ContinuousLinearMap.ext
  intro g
  apply smul_right_injective _ hα
  apply Lp.ext
  exact (hS g).trans (readout_ae μ p k b hk hI hp g).symm

#print axioms source_identity
#print axioms alpha_abs
#print axioms prefactor
#print axioms alpha_amplitude
#print axioms incident_adjoint
#print axioms readout_ae
end Helmholtz.Instability.P1HS
