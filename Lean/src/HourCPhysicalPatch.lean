import HourCPlanePhase

/-!
Construction of the patch differentiation, radiation and testing
laws for the physical disk. The same weak graph extension of P is
used on the range of the resolvent, compact functions and the input.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable (M : Model ℂ) (hl : ∀ z, M.ℓ z = z.im)

theorem base_commute (N : ℝ) (a : ℤ) (u : X) :
    baseOp area coordinates M (multiply (character M N a) u) =
      multiply (character M N a) (baseOp area coordinates M u) := by
  change ((multiply (baseValue coordinates M)).comp (multiply (character M N a))) u =
    ((multiply (character M N a)).comp (multiply (baseValue coordinates M))) u
  rw [compose,compose,mul_comm (baseValue coordinates M)]

theorem horizontal_action {h : ℝ} {F : DiskOp} {B : ℂ → ℂ} (hh : 0 < h)
    (hu : Fundamental B) (hf : Represents area F (radial coordinates h B))
    (u : X) (hs : u ∈ tests) :
    action M h u - derivOp h Complex.I (derivOp h Complex.I u) =
      derivOp h 1 (derivOp h 1 u) - u - baseOp area coordinates M u := by
  obtain ⟨f,rfl⟩ := hs
  rw [compact_action M hh hu hf,differential,kinetic_split]
  abel

include hl in
theorem preserves_tests (N : ℝ) (a : ℤ) (u : X) (hs : u ∈ tests) :
    multiply (character M N a) u ∈ tests := by
  obtain ⟨f,rfl⟩ := hs
  exact ⟨_,(mod_insert M hl N a f).symm⟩

include hl in
theorem horizontal_commute {h : ℝ} {F : DiskOp} {B : ℂ → ℂ} (hh : 0 < h)
    (hu : Fundamental B) (hf : Represents area F (radial coordinates h B))
    (N : ℝ) (a : ℤ) (u : X) (hs : u ∈ tests) :
    action M h (multiply (character M N a) u) -
      derivOp h Complex.I (derivOp h Complex.I (multiply (character M N a) u)) =
    multiply (character M N a) (action M h u - derivOp h Complex.I (derivOp h Complex.I u)) := by
  have he (v : X) (hv : v ∈ tests) :
      derivOp h 1 (multiply (character M N a) v) =
        multiply (character M N a) (derivOp h 1 v) := by
    simpa only [Complex.one_im,mul_zero,zero_smul,add_zero] using!
      derivative_modulation M hl N h 1 a v hv
  rw [horizontal_action M hh hu hf _ (preserves_tests M hl _ _ _ hs),
    horizontal_action M hh hu hf u hs,he u hs,he _ (deriv_closed _ _ u hs),
    base_commute,map_sub,map_sub]

variable {J : ℕ} (F : ℝ → DiskOp) (A : Op ℂ LocalOp) (q : Bool → Slice ℂ)

structure BackgroundData (M : Model ℂ) (F : ℝ → DiskOp) (B : ℂ → ℂ) : Prop where
  bg : M.Background
  support : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2
  axis : ∀ z, M.ℓ z = z.im
  normal : Normalized B
  fundamental : Fundamental B
  represents : ∀ k : ℝ, 1 ≤ k → Represents area (F k) (radial coordinates k⁻¹ B)
  gps : ∀ k : ℝ, 1 ≤ k → GPSDirect k⁻¹ (F k)

theorem window_k (w : Window J) : 1 ≤ w.k := w.large.trans w.mid

variable {M F} {B : ℂ → ℂ}
def physicalPatch (data : BackgroundData M F B) (U : LocalClass M J) :
    RealWindow.Patch (diskAlgebra M U) (diskChannel M F A q (physicalP M)) where
  dy w := derivOp w.k⁻¹ Complex.I
  smooth _ := tests
  dz w a v hv := by
    have he : w.k⁻¹*w.N = w.μ := by rw [Point.μ,div_eq_mul_inv,mul_comm]
    simpa only [Complex.I_im,mul_one,he] using!
      derivative_modulation M data.axis w.N w.k⁻¹ Complex.I a v hv
  dx w a v hv := horizontal_commute M data.axis (inv_pos.mpr w.kpos) data.fundamental
    (data.represents w.k (window_k w)) w.N a v hv
  diff w v hv := deriv_closed _ _ _ hv
  modulate w a v hv := preserves_tests M data.axis w.N a v hv
  outgoing w v hv := by
    obtain ⟨f,rfl⟩ := hv
    exact compact_inverse M data.bg data.support (inv_pos.mpr w.kpos)
      (inv_le_one_of_one_le₀ (window_k w)) (data.gps w.k (window_k w)) data.fundamental
      (data.represents w.k (window_k w)) f
  testing w v hv := by
    obtain ⟨f,rfl⟩ := hv
    exact detector_zero M data.bg data.support (window_k w) (data.gps w.k (window_k w))
      data.normal data.fundamental (data.represents w.k (window_k w)) f w.aux.1
  bounded w a v := phase_bound M w.N a v

theorem physical_inverse (data : BackgroundData M F B) (w : Window J) (x : X) :
    physicalP M w ((diskChannel M F A q (physicalP M)).G w x) = x :=
  source_inverse M data.bg data.support (inv_pos.mpr w.kpos)
    (inv_le_one_of_one_le₀ (window_k w)) (data.gps w.k (window_k w)) data.fundamental
    (data.represents w.k (window_k w)) x

#print axioms horizontal_commute
#print axioms physicalPatch
#print axioms physical_inverse
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
