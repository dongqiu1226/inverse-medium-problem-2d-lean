import Helmholtz.P1S6Disk
import Helmholtz.P1S6Medium

/-! Lemma 6.2, lines 2310–2332. Class C. Exact Fourier translation for the two real harmonics of the physical perturbation. The identities concern L² fields, with no continuity imposed on their representatives. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


variable (M : Model ℂ)

def envelope : C(ℂ,ℝ) := ⟨M.χ,M.sc.continuous⟩

def probe (φ : C(ℂ,ℝ)) (h : ℝ) (ξ : ℂ) : C(Disk,ℂ) :=
  ⟨fun z => (φ (coordinates z) : ℂ) *
    Complex.exp (((inner ℝ (coordinates z) ξ / h : ℝ) : ℂ) * Complex.I),by fun_prop⟩

def offset (h N : ℝ) := (h*N) • riesz ℂ M.ℓ

theorem phase_shift {h : ℝ} (hh : 0 < h) (N : ℝ) (ξ z : ℂ) :
    Complex.exp (((inner ℝ z (ξ + offset M h N) / h : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((inner ℝ z ξ / h : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((N * M.ℓ z : ℝ) : ℂ) * Complex.I) := by
  have he : inner ℝ z (ξ + offset M h N) / h = inner ℝ z ξ / h + N * M.ℓ z := by
    rw [inner_add_right,offset,real_inner_smul_right,riesz_inner]
    field_simp
  rw [he,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem probe_shift {h : ℝ} (hh : 0 < h) (N : ℝ) (ξ : ℂ) (φ : C(ℂ,ℝ)) :
    waveValue coordinates M N * probe φ h ξ + waveValue coordinates M N * probe φ h ξ =
      probe (φ * envelope M) h (ξ + offset M h N) +
      probe (φ * envelope M) h (ξ + offset M h (-N)) := by
  apply ContinuousMap.ext
  intro z
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply]
  simp only [waveValue,probe,envelope,Q,ripple,ContinuousMap.coe_mk,ContinuousMap.mul_apply,
    phase_shift M hh,Complex.ofReal_mul,Complex.ofReal_cos,Complex.cos,Complex.ofReal_neg]
  ring

def sample (φ : C(ℂ,ℝ)) (h : ℝ) (ξ : ℂ) (u : Waves area) :=
  inner ℂ (embed area (probe φ h ξ)) u

theorem sample_shift {h : ℝ} (hh : 0 < h) (N : ℝ) (ξ : ℂ) (φ : C(ℂ,ℝ)) (u : Waves area) :
    2 * sample φ h ξ (waveOp area coordinates M N u) =
      sample (φ * envelope M) h (ξ + offset M h N) u +
      sample (φ * envelope M) h (ξ + offset M h (-N)) u := by
  unfold sample
  rw [two_mul,← adjoint_inner_left,self_wave,waveOp,pointwise_embed,
    ← inner_add_left,← map_add,probe_shift M hh,map_add,inner_add_left]


#print axioms envelope
#print axioms probe
#print axioms offset
#print axioms phase_shift
#print axioms probe_shift
#print axioms sample
#print axioms sample_shift
end Cone
end Helmholtz.Instability.P1HS

