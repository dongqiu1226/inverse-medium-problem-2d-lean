import WFC2Evolution
import WFC2Growth

/-! Section 6, equations (generator) and (derivative). Identify every
actual derivative, including both endpoints, with the derivative of the
physical field expression on the same disk. The Hilbert–Schmidt lift is
the one used by common_growth, independently of order and frequency window. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real ComplexConjugate Topology
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι : Type} (basis : HilbertBasis ι ℂ (Waves arc))
    (M : Model ℂ) (F : ℝ → DiskOp) {B : ℂ → ℂ}

def physicalField (N k u : ℝ) : Waves arc →L[ℂ] Waves area :=
  incident area coordinates k + mediumGreen M N (F k) u ∘L
    (physicalV M N u ∘L incident area coordinates k)

def fieldGenerator (N k u : ℝ) : Act (Waves arc) :=
  ((k:ℂ)^2*gamma) • ((physicalField M F N k u)† ∘L
    (waveOp area coordinates M N ∘L physicalField M F N k u))

set_option maxHeartbeats 2500000 in
theorem field_jets (N k : ℝ) (hk : 1 ≤ k) (hj : Normalized B) (hu : Fundamental B)
    (hf : Represents area (F k) (radial coordinates k⁻¹ B))
    (hd : GPSDirect k⁻¹ (F k))
    (hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u))
    (u : ℝ) (h : u ∈ opened N) (m : ℕ) :
    let S := commonScatter M F N k
    let V := iteratedDeriv m (commonGenerator basis M F N k) u
    includeHS basis V = iteratedDeriv m ((fun t => star (S t)) * deriv S) u ∧
    includeHS basis V = iteratedDeriv m (fieldGenerator M F N k) u := by
  have hk' := zero_lt_one.trans_le hk
  have ht := inv_pos.mpr hk'
  have ht' := inv_le_one_of_one_le₀ hk
  have hi := radial_integrable_full hu ht
  rw [radial_eq coordinates k⁻¹ B ht hj,inv_inv] at hf
  let G := mediumGreen M N (F k)
  let L := baseOp area coordinates M
  let Q := waveOp area coordinates M N
  let S := commonScatter M F N k
  have he (t : ℝ) (ht₀ : t ∈ opened N) := physical_volume M N t hd ht ht' (hv t ht₀)
  have hfree : ∀ t ∈ opened N, ∀ y, G t y = F k (y + (L+t • Q) (G t y)) :=
    fun t ht₀ => (he t ht₀).1
  have hzero : ∀ t ∈ opened N, ∀ y, y = F k ((L+t • Q) y) → y = 0 :=
    fun t ht₀ => (he t ht₀).2.1
  obtain ⟨U,hU,_⟩ := incident_columns area coordinates k basis
  have hS (t : ℝ) (_ : t ∈ opened N) (g : Waves arc) :
      (alpha k • ((S t - 1) g) : Waves arc) =ᵐ[arc]
      fun θ => amplitude k * ∫ z, conj (planePhase k (coordinates z) θ) *
        ((L+t • Q) (includeHS basis (columnTotal basis G Q L U t) g)) z ∂area := by
    rw [total_formula area coordinates basis hU]
    unfold S commonScatter scatter
    rw [inv_inv]
    exact stationary_ae area coordinates k (physicalV M N t) (G t) hk' g
  obtain ⟨f,hs⟩ := lift_green area coordinates basis hk' hU disk_dense
    (radial_integrable coordinates k⁻¹ B hi) (radial_symmetry coordinates k⁻¹ B) hf
    (self_base _ _ _) (self_wave _ _ _ _) (opened_open N) hfree hzero hS
  have hsmooth := jets_smooth (f:=f) (opened_open N)
    (fun v hv' => regular_generator basis hk (opened_open N) hv' G Q L U f
      (resolvent_law G Q L (F k) hfree hzero) (fun w hw => (hs w hw).2.2.2.2)) m
  have hloc := common_eq basis M F (N:=N) (k:=k) (f:=f)
    (fun v hv' => (hs v hv').2.2.2.1) h
  have ho := (opened_open N).mem_nhds h
  have h₁ : (fun t => includeHS basis (f t)) =ᶠ[𝓝 u] (fun t => star (S t)) * deriv S := by
    filter_upwards [ho] with v hv' using (hs v hv').2.2.2.1
  have h₂ : (fun t => includeHS basis (f t)) =ᶠ[𝓝 u] fieldGenerator M F N k := by
    filter_upwards [ho] with v hv'
    have hV : includeHS basis (columnTotal basis G Q L U v) = physicalField M F N k v :=
      ContinuousLinearMap.ext (total_formula area coordinates basis hU v)
    rw [(hs v hv').2.2.2.2,hV]
    rfl
  have hder := (differentiate (includeHS basis) (hsmooth.contDiffAt ho)).symm
  dsimp only
  rw [hloc.iteratedDeriv_eq m]
  exact ⟨hder.trans (h₁.iteratedDeriv_eq m),hder.trans (h₂.iteratedDeriv_eq m)⟩

#print axioms physicalField
#print axioms fieldGenerator
#print axioms field_jets
end Helmholtz.Instability.P1HS.Cone
