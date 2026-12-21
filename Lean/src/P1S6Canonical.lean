import P1S6PhysicalDisk
import Helmholtz.P1S6AngularSmooth
import Helmholtz.P1S6GPSDirect

/-! Section 6, lines 2281–2295, 2490–2513. Class C. The scattering matrix and the genuine smooth generator are both determined by the free kernel, including on an open neighborhood of the two endpoints. -/
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Model P1Flow.Cutoff
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι : Type} (b : HilbertBasis ι ℂ (Waves arc))
  (M : Model ℂ) (N : ℝ) {t : ℝ} {F : DiskOp} {B : ℂ → ℂ}

def mediumGreen (F : DiskOp) (u : ℝ) := volumeInverse F (physicalV M N u)

def scatter (t : ℝ) (F : DiskOp) (u : ℝ) :=
  stationary area coordinates t⁻¹ (physicalV M N u) (mediumGreen M N F u)

set_option maxHeartbeats 1700000 in
theorem canonical (ht : 0 < t) (ht' : t ≤ 1) (hj : Normalized B) (hb : Fundamental B)
    (hf : Represents area F (radial coordinates t B)) (hd : GPSDirect t F)
    (hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u)) :
    ∃ f : ℝ → Columns ι (Waves arc), ∀ u ∈ opened N,
      DifferentiableAt ℝ (scatter M N t F) u ∧
      star (scatter M N t F u) * scatter M N t F u = 1 ∧
      scatter M N t F u * star (scatter M N t F u) = 1 ∧
      includeHS b (f u) = star (scatter M N t F u) * deriv (scatter M N t F) u ∧
      ∀ j : ℕ, DifferentiableAt ℝ (iteratedDeriv j f) u := by
  have hi := radial_integrable_full hb ht
  have hf' := hf
  rw [radial_eq coordinates t B ht hj] at hf'
  let G := mediumGreen M N F
  let L := baseOp area coordinates M
  let Q := waveOp area coordinates M N
  have he (u : ℝ) (hu : u ∈ opened N) := physical_volume M N u hd ht ht' (hv u hu)
  have hfree : ∀ u ∈ opened N, ∀ y, G u y = F (y + (L+u • Q) (G u y)) :=
    fun u hu => (he u hu).1
  have hzero : ∀ u ∈ opened N, ∀ y, y = F ((L+u • Q) y) → y = 0 :=
    fun u hu => (he u hu).2.1
  obtain ⟨U,hU,_⟩ := incident_columns area coordinates t⁻¹ b
  have hs (u : ℝ) (_ : u ∈ opened N) (g : Waves arc) :
      (alpha t⁻¹ • ((scatter M N t F u - 1) g) : Waves arc) =ᵐ[arc]
      fun θ => amplitude t⁻¹ * ∫ z, conj (planePhase t⁻¹ (coordinates z) θ) *
        ((L+u • Q) (includeHS b (columnTotal b G Q L U u) g)) z ∂area := by
    rw [total_formula area coordinates b hU]
    exact stationary_ae area coordinates t⁻¹ (physicalV M N u) (G u) (inv_pos.mpr ht) g
  obtain ⟨f,hf₀⟩ := lift_green area coordinates b (inv_pos.mpr ht) hU disk_dense
    (radial_integrable coordinates t B hi) (radial_symmetry coordinates t B) hf'
    (self_base _ _ _) (self_wave _ _ _ _) (opened_open N) hfree hzero hs
  refine ⟨f,fun u hu => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hf₀ u hu
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  exact regular_generator b (one_le_inv₀ ht |>.mpr ht') (opened_open N) hu G Q L U f
    (resolvent_law G Q L F hfree hzero) (fun v hv => (hf₀ v hv).2.2.2.2)

#print axioms mediumGreen
#print axioms scatter
#print axioms canonical
end Helmholtz.Instability.P1HS
