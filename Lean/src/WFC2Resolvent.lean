import WFC2Mismatch
import Helmholtz.BornCancellation
import Helmholtz.P1Evolution

/-! TeX 2281–2295 and 2489–2509, C. Hilbert–Schmidt smoothness of
the stationary displacement itself, in the open slab used for 6.3. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real ComplexConjugate Topology
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace
namespace Cone
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    (M : Model ℂ) (N k : ℝ) (F : DiskOp)

theorem physical_resolvent (hk : 1 ≤ k) (hd : GPSDirect k⁻¹ F)
    (hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u)) :
    ∀ t ∈ opened N, ∀ s ∈ opened N, ∀ y,
      mediumGreen M N F s y - mediumGreen M N F t y =
        (s-t) • mediumGreen M N F t (waveOp area coordinates M N (mediumGreen M N F s y)) := by
  have he (u : ℝ) (hu : u ∈ opened N) := physical_volume M N u hd
    (inv_pos.mpr (zero_lt_one.trans_le hk)) (inv_le_one_of_one_le₀ hk) (hv u hu)
  exact resolvent_law (mediumGreen M N F) (waveOp area coordinates M N)
    (baseOp area coordinates M) F (fun u hu => (he u hu).1) (fun u hu => (he u hu).2.1)

#print axioms physical_resolvent
end Cone
end Helmholtz.Instability.P1HS
