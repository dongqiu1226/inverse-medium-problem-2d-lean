import Helmholtz.P1S6UniformOrder
import Helmholtz.P1S6Projected

/-! Lemma 6.2, lines 2310–2332, 2434–2489. Class C. Uniformly negligible unordered physical contributions, including the k² normalization and the exact test field for each direction. There is no upper wave-number restriction for this part. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


open Hankel
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable (M : Model ℂ) (lee : LeeFlow (Phase ℂ))
    {I ι : Type} [LinearOrder ι] {χ : ContDiffBump (0:ℂ)}
    {K : Mask ℂ} {B : ℂ → ℂ} {A : Op ℂ LocalOp}
    {e d : ℂ} {a b w c σ l : ℝ}

theorem physical_unordered (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (t N : I → ℝ) (F : I → LocalOp) (θ₁ θ₂ : I → Angle)
    (ht : ∀ i, 0 < t i) (hn : ∀ i, 1 ≤ N i) (htn : ∀ i, t i ≤ (N i ^ 2)⁻¹)
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hz : ZeroEstimate A) (hp : LocalPrinciple A lee)
    (hL : Localization A) (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i, GPSDirect (t i) (F i))
    (hs : M.Channel e d a b w c) (hσ : |σ| = 1) (hlc : c ≤ l)
    (h₁ : InteriorRegularity) (h₂ : GreenTesting) (h₃ : GradientPlancherel)
    (hψ : Pseudolocal A) (hj : Normalized B)
    (p : Slice ℂ) (hsm : ContDiff ℝ ∞ p) (hcomp : HasCompactSupport p)
    (hcone : ∀ x ∈ tsupport p, l ≤ σ * inner ℝ e x.2)
    (P : ι → Model ℂ) (hP : ∀ i, PatchInside e d a b w (P i))
    (hsep : ∀ i j, j < i → ReversedPair e σ (P i) (P j))
    (L : List ι) (hbad : ¬ L.Pairwise (· ≤ ·)) (z : ℂ) (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, C ≤ N i →
      ‖(t i^2)⁻¹ • (z * bilinear (total M (F i) (t i) (θ₂ i))
        (pathAt M (F i) (N i) (projected M A p (F i) (t i) (θ₁ i)) (L.map P)))‖ ≤ C * t i^j := by
  have ht' (i : I) : t i ≤ 1 := (htn i).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (hn i)))
  refine uniform_unordered M lee bg hb t N F
    (fun i => projected M A p (F i) (t i) (θ₁ i)) θ₂ ht hn htn hk hr hw hz hp hL hB hu hf hg
    hs hσ hlc h₁ h₂ h₃ ?_ P hP hsep L hbad z j
  intro s ha hN
  have hl := (two_scales (h:=fun i => t (s i)) (fun i => hn (s i))
    (fun i => ht (s i)) (fun i => htn (s i)) hN).1
  exact projected_input M lee bg hb (fun i => ht (s i)) (fun i => ht' (s i))
    (fun i => hg (s i)) ha hl hz hp hL hψ hj hu (fun i => hf (s i))
    (fun i => θ₁ (s i)) p hsm hcomp hcone


#print axioms physical_unordered
end Cone
end Helmholtz.Instability.P1HS

