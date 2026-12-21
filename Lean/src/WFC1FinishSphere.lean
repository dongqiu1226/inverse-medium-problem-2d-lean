import WFC1FinishDegree

/-! main.tex, lines 2399–2402. Input the usual orthonormal basis
of smooth scalar harmonics on the unit sphere. Build the degree
resolution, all its bounded multipliers, the wave group, and the
antipodal action in that same L² space. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open Helmholtz.Instability.Sphere
open Helmholtz.Optimality.AngularParity

/-- Classical spherical harmonics with multiplicity 2j+1. The
pointwise representatives may be their homogeneous harmonic
polynomials extended to the ambient three-dimensional space. -/
structure HarmonicBasis (μ : Measure Triple) where
  basis : HilbertBasis Index ℂ (Waves μ)
  polynomial : Index → Triple → ℂ
  represents : ∀ i, ∀ᵐ z ∂μ, basis i z = polynomial i z
  harmonic : ∀ i, Harmonic i.1 (polynomial i)
  homogeneous : ∀ i z, polynomial i (-z) = (-1:ℂ)^i.1 * polynomial i z
  measure : MeasurePreserving (fun z : Triple => -z) μ μ

namespace HarmonicBasis
variable {μ : Measure Triple} (H : HarmonicBasis μ)

def reflection : Waves μ →L[ℂ] Waves μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun z : Triple => -z) H.measure).toContinuousLinearMap

theorem reflection_ae (u : Waves μ) :
    ∀ᵐ z ∂μ, H.reflection u z = u (-z) :=
  Lp.coeFn_compMeasurePreserving u H.measure

theorem reflection_column (i : Index) :
    H.reflection (H.basis i) = (-1:ℂ)^i.1 • H.basis i := by
  apply Lp.ext
  filter_upwards [H.reflection_ae (H.basis i),H.represents i,
    H.measure.quasiMeasurePreserving.ae (H.represents i),
    Lp.coeFn_smul ((-1:ℂ)^i.1) (H.basis i)] with z ha hb hc hd
  rw [ha,hd,Pi.smul_apply,smul_eq_mul,hb,hc,H.homogeneous]

def multiplier (t : ℝ) (j : ℕ) := turn (-(t*((j:ℝ)+1/2)))

theorem multiplier_bound (t : ℝ) (j : ℕ) : ‖multiplier t j‖ ≤ 1 :=
  (turn_unit _).le

def wave (t : ℝ) : Waves μ →L[ℂ] Waves μ :=
  (degree_diagonal H.basis (multiplier t) 1 zero_le_one (multiplier_bound t)).choose

theorem wave_degree (t : ℝ) (j : ℕ) (u : Waves μ) (h : u ∈ degreeSpace H.basis j) :
    H.wave t u = multiplier t j • u :=
  (degree_diagonal H.basis (multiplier t) 1 zero_le_one
    (multiplier_bound t)).choose_spec.2.1 j u h

def chart : SphereChart (Waves μ) where
  D := degreeSpace H.basis
  U := H.wave
  P := H.reflection
  degrees := by
    refine ⟨fun u => ⟨fun j => degreePart H.basis j u,degree_sum H.basis u,
      fun j => degree_mem H.basis j u⟩,?_⟩
    intro j u hu
    exact ⟨degree_eigen H.basis (c:=fun j => (-1:ℂ)^j) H.reflection_column j u hu,
      fun t => H.wave_degree t j u hu⟩

def decomposition : Resolution H.chart where
  mode := degreePart H.basis
  coeff := columnAt H.basis
  separate := degree_separate H.basis
  degree := degree_mem H.basis
  synthesis := degree_sum H.basis
  diagonal := degree_diagonal H.basis

theorem coefficient_formula (j m : ℕ) (u : Waves μ) :
    H.decomposition.coeff j m u =
      ∫ z, conj (H.polynomial (indexAt j m) z)*u z ∂μ := by
  change inner ℂ (H.basis (indexAt j m)) u = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [H.represents (indexAt j m)] with z hz
  rw [hz]
  simp [RCLike.inner_apply,mul_comm]

def spectral : SpectralData H.chart where
  resolution := H.decomposition
  measure := H.measure
  parity := H.reflection_ae
  scalar := fun j m => ⟨_,H.harmonic (indexAt j m),H.coefficient_formula j m⟩

theorem spectral_nonempty : Nonempty (SpectralData H.chart) := ⟨H.spectral⟩

theorem half_turn (u : Waves μ) :
    ∀ᵐ z ∂μ, H.wave π u z = -Complex.I * u (-z) := by
  change ∀ᵐ z ∂μ, H.chart.U π u z = -Complex.I * u (-z)
  rw [spectral_half H.chart.degrees]
  filter_upwards [Lp.coeFn_smul (-Complex.I) (H.chart.P u),H.reflection_ae u] with z ha hb
  rw [ha,Pi.smul_apply,smul_eq_mul]
  exact congrArg (fun c : ℂ => -Complex.I*c) hb

#print axioms spectral
#print axioms half_turn
end HarmonicBasis
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
