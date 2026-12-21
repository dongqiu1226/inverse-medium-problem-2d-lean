import Helmholtz.P1S6Adjoint
import Helmholtz.P1S6RadialIntegrable

/-! Lemma 6.2, lines 2310–2332. Class C. The disk Green identity yields the genuine plane-wave equation at every incident direction. Continuity upgrades an almost-everywhere angular identity. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


open TestSpace
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {h : ℝ} {B : ℂ → ℂ} {F : Waves area →L[ℂ] Waves area}

def beam (k : ℝ) : C(Angle,Waves area) :=
  rectRows area (transposeKernel ((planeRows k).comp coordinates))

theorem beam_value (k : ℝ) (θ : Angle) :
    (beam k θ : Disk → ℂ) =ᵐ[area] fun z => planePhase k (coordinates z) θ := by
  let K := (planeRows k).comp coordinates
  refine (embed_ae area (star (transposeKernel K θ))).trans (ae_of_all _ fun z => ?_)
  change conj (conj (planePhase k (coordinates z) θ)) = _
  exact star_star _

theorem beam_energy (k : ℝ) (θ : Angle) : ‖beam k θ‖^2 = area.real univ := by
  let K := (planeRows k).comp coordinates
  rw [show beam k θ = embed area (star (transposeKernel K θ)) by rfl, embed_energy]
  have he (z : Disk) : ‖star (transposeKernel K θ) z‖^2 = 1 := by
    change ‖conj (conj (planePhase k (coordinates z) θ))‖^2 = 1
    rw [Complex.norm_conj,Complex.norm_conj,phase_unit,one_pow]
  simp only [he,integral_const,smul_eq_mul,mul_one]

theorem beam_annihilate {v : Waves area}
    (hv : ((incident area coordinates h)†) v = 0) (θ : Angle) :
    inner ℂ v (beam h θ) = 0 := by
  change ((rect area arc ((planeRows h).comp coordinates))†) v = 0 at hv
  rw [rect_adjoint] at hv
  change embed arc (synthesize (beam h) v) = 0 at hv
  have he : synthesize (beam h) v = 0 := by
    apply ContinuousMap.toLp_injective (p:=2) (μ:=arc) (𝕜:=ℂ)
    rw [map_zero]
    exact hv
  have hf : inner ℂ (beam h θ) v = 0 := DFunLike.congr_fun he θ
  rw [← inner_conj_symm, hf, map_zero]

theorem beam_weak (hh : 0 < h) (hj : Normalized B) (hu : Fundamental B)
    (hf : Represents area F (radial coordinates h B)) (θ : Angle) (f : CompactTest) :
    inner ℂ (freeDifferential h f) (beam h⁻¹ θ) = 0 := by
  have hi := radial_integrable_full hu hh
  have he := disk_inverse hu hh hi hf
  rw [radial_eq coordinates h B hh hj] at hf
  have hh' := free_jump area coordinates h⁻¹ disk_dense (K:=radialReal coordinates h B)
    hi.re (radial_symmetry coordinates h B) hf
  have hg : ((h⁻¹:ℝ):ℂ)^2 * gamma ≠ 0 := by
    unfold gamma
    have hp := Real.pi_pos
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hh.ne')))
      (div_ne_zero Complex.I_ne_zero (by exact_mod_cast (by positivity : (4:ℝ)*π ≠ 0)))
  exact beam_annihilate (incident_zero he hg hh' f) θ


#print axioms beam
#print axioms beam_value
#print axioms beam_energy
#print axioms beam_annihilate
#print axioms beam_weak
end Cone
end Helmholtz.Instability.P1HS

