import P1S6PhysicalTests
import Helmholtz.P1S6Disk
import Helmholtz.P1S6Stationary
import Helmholtz.P1S6MediumBounds

/-! Section 6, lines 2281–2295, 2490–2583, C. The scattering matrix is defined by the stationary volume equation on the Euclidean disk for the actual oscillating medium. -/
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

def contrast (N u : ℝ) := baseOp area coordinates M + u • waveOp area coordinates M N

def matrix (x : Regime) (G : ℝ → Act (Waves area)) (u : ℝ) :=
  stationary area coordinates x.h⁻¹ (contrast M x.N u) (G u)

include lee in
set_option maxHeartbeats 2500000 in
theorem physical_medium {τ : Type} (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hl : LeftEstimate e A P) (hr : RightEstimate e A D) (hz : ZeroEstimate A)
    (hk : Realizes volume (density χ) K) (hc' : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hw' : Position area coordinates A)
    (hB : Hankel.Outgoing B) (hj : Normalized B)
    {C : ℝ} (hc : 1 ≤ C) (m : ℕ) :
    ∃ S₀ K₀ : ℝ, 1 ≤ S₀ ∧ 0 < K₀ ∧ ∃ Z : ℕ, ∀ x : Regime, S₀ ≤ x.N → x.h ≤ 1 →
    ∀ (G : ℝ → Act (Waves area)) (F : Act (Waves area)) (j d : τ → Waves area) (O : Set ℝ),
    Integrable (Function.uncurry (radial coordinates x.h B)) (area.prod area) →
    Represents area F (radial coordinates x.h B) → ‖F‖ ≤ C*x.h⁻¹ →
    IsOpen O → (∀ u, |u| ≤ (x.N^3)⁻¹ → u ∈ O) →
    (∀ u ∈ O, ∀ y, G u y = F (y + contrast M x.N u (G u y))) →
    (∀ u ∈ O, ∀ y, y = F (contrast M x.N u y) → y = 0) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖G u‖ ≤ C*x.h⁻¹) →
    (x.N < x.h⁻¹ →
      DenseRange j ∧ Inverse j d F ∧
      (∀ u, ∀ hu : |u| ≤ (x.N^3)⁻¹, OnTests j d (contrast M x.N u) x.h (input M.p 0 (atParam x u hu))
        (cutOp K A) (cutLeft K P) (cutRight K D))) →
    ∃ f : ℝ → Columns ι (Waves arc),
      (∀ u ∈ O, DifferentiableAt ℝ (matrix M x G) u ∧
        star (matrix M x G u) * matrix M x G u = 1 ∧ matrix M x G u * star (matrix M x G u) = 1 ∧
        includeHS b (f u) = star (matrix M x G u) * deriv (matrix M x G) u) ∧
      ‖iteratedDeriv m f x.b‖ ≤ K₀*x.h⁻¹^(3/2:ℝ)*x.N^Z := by
  obtain ⟨C',hC',hbound⟩ := medium_bound area coordinates M bg hc
  obtain ⟨S₀,K₀,hS₀,hK₀,Z,h⟩ := physical_tests (τ:=τ) area coordinates b M lee e A P D bg hl hr hz
    disk_dense coord_embed coord_area hk hc' hw hB hj (hc.trans hC') m
  refine ⟨S₀,K₀,hS₀,hK₀,Z,?_⟩
  intro x hN ht G F j d O hi hf hfn ho hs hfree hzero hres hup
  obtain ⟨U,hu,_⟩ := incident_columns area coordinates x.h⁻¹ b
  have he := mul_le_mul_of_nonneg_right hC' (inv_pos.mpr x.hp).le
  refine h x hN ht (matrix M x G) G (waveOp area coordinates M x.N) (baseOp area coordinates M)
    U F (pointwise area (shading coordinates)) j d (shading coordinates) O
    (shade_support coordinates) (pointwise_embed _ _) hi hf (hfn.trans he) hu
    (self_base _ _ _) (self_wave _ _ _ _) ho hs hfree hzero
    (fun u hub => (hres u hub).trans he) (hbound x).2 (hbound x).1 ?_ ?_
  · intro u _ g
    simp only [total_formula area coordinates b hu]
    exact stationary_ae area coordinates x.h⁻¹ (contrast M x.N u) (G u) (inv_pos.mpr x.hp) g
  · exact fun hx => ⟨quantize_wave _ _ _ hw' x,
      fun u _ v => shade_preserves _ _ _ bg hb x.N u v,hup hx⟩

#print axioms contrast
#print axioms matrix
#print axioms physical_medium
end Helmholtz.Instability.P1HS
