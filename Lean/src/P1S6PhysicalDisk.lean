import P1S6PhysicalMedium
import Helmholtz.P1S6RadialIntegrable
import Helmholtz.P1S6WignerDomain

/-! Section 6, lines 2281–2295, 2490–2583, C. Actual local differential and Green identities from a unit-wavenumber distributional fundamental solution and the ordinary uncut Weyl definitions. -/
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Model P1Flow.Cutoff TestSpace
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι : Type} (b : HilbertBasis ι ℂ (Waves arc))
  {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  (M : Model ℂ) (lee : LeeFlow (Phase ℂ)) (e : OrthonormalBasis (Fin 2) ℝ ℂ)
  (A : Op ℂ (Act (Waves area))) (P D : CompOp ℂ (Act (Waves area)))

include lee in
set_option maxHeartbeats 2500000 in
theorem physical_disk (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hl : LeftEstimate e A P) (hr : RightEstimate e A D) (hz : ZeroEstimate A)
    (hk : Realizes volume (density χ) K) (hc' : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hw' : Position area coordinates A)
    (hd : WeylDefinitions A P D) (hB : Hankel.Outgoing B) (hj : Normalized B)
    (hu : Fundamental B) {C : ℝ} (hc : 1 ≤ C) (m : ℕ) :
    ∃ S₀ K₀ : ℝ, 1 ≤ S₀ ∧ 0 < K₀ ∧ ∃ Z : ℕ, ∀ x : Regime, S₀ ≤ x.N → x.h ≤ 1 →
    ∀ (G : ℝ → Act (Waves area)) (F : Act (Waves area)) (O : Set ℝ),
    Represents area F (radial coordinates x.h B) → ‖F‖ ≤ C*x.h⁻¹ →
    IsOpen O → (∀ u, |u| ≤ (x.N^3)⁻¹ → u ∈ O) →
    (∀ u ∈ O, ∀ y, G u y = F (y + contrast M x.N u (G u y))) →
    (∀ u ∈ O, ∀ y, y = F (contrast M x.N u y) → y = 0) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖G u‖ ≤ C*x.h⁻¹) →
    ∃ f : ℝ → Columns ι (Waves arc),
      (∀ u ∈ O, DifferentiableAt ℝ (matrix M x G) u ∧
        star (matrix M x G u) * matrix M x G u = 1 ∧ matrix M x G u * star (matrix M x G u) = 1 ∧
        includeHS b (f u) = star (matrix M x G u) * deriv (matrix M x G) u) ∧
      ‖iteratedDeriv m f x.b‖ ≤ K₀*x.h⁻¹^(3/2:ℝ)*x.N^Z := by
  obtain ⟨S₀,K₀,hS₀,hK₀,Z,h⟩ := physical_medium (τ:=CompactTest) b M lee e A P D
    bg hb hl hr hz hk hc' hw hw' hB hj hc m
  refine ⟨S₀,K₀,hS₀,hK₀,Z,?_⟩
  intro x hN ht G F O hf hfn ho hs hfree hzero hres
  have hi := radial_integrable_full hu x.hp
  refine h x hN ht G F insertTest (freeDifferential x.h) O hi hf hfn ho hs hfree hzero hres ?_
  intro _
  exact ⟨test_dense,disk_inverse hu x.hp hi hf,
    fun u hub => true_products M (atParam x u hub) hd hk hc'⟩

#print axioms physical_disk
end Helmholtz.Instability.P1HS
