import Helmholtz.P1S6PhysicalOrder
import Helmholtz.P1S6ConeSymbol
import Helmholtz.P1S6DropPaths

/-! Lemma 6.2, lines 2310–2332, 2434–2489. Class C. A nontrivial smooth cone cutoff and uniform reduction of the finite physical expansion to ordered trajectories. No upper bound on k is needed in this reduction. -/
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

omit [LinearOrder ι] in
def pathWeight (A : Op ℂ LocalOp) (F : LocalOp) (t N : ℝ) (θ₁ θ₂ : Angle)
    (p : Slice ℂ) (P : ι → Model ℂ) (z : ℂ) (L : List ι) :=
  (t^2)⁻¹ • (z * bilinear (total M F t θ₂)
    (pathAt M F N (projected M A p F t θ₁) (L.map P)))

theorem ordered_reduction (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (t N : I → ℝ) (F : I → LocalOp) (θ₁ θ₂ : I → Angle)
    (ht : ∀ i, 0 < t i) (hn : ∀ i, 1 ≤ N i) (htn : ∀ i, t i ≤ (N i ^ 2)⁻¹)
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hz : ZeroEstimate A) (hp : LocalPrinciple A lee)
    (hL : Localization A) (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i, GPSDirect (t i) (F i))
    (hs : M.Channel e d a b w c) (hσ : |σ| = 1) {δ : ℝ} (hδ : 0 < δ) (hlc : c ≤ 1 - 2*δ)
    (h₁ : InteriorRegularity) (h₂ : GreenTesting) (h₃ : GradientPlancherel)
    (hψ : Pseudolocal A) (hj : Normalized B)
    (P : ι → Model ℂ) (hP : ∀ i, PatchInside e d a b w (P i))
    (hsep : ∀ i j, j < i → ReversedPair e σ (P i) (P j))
    (z : ℂ) (S : Finset (List ι)) :
    ∃ p : Slice ℂ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧
      (∀ x ∈ tsupport p, 1 - 2*δ ≤ σ * inner ℝ e x.2) ∧
      (∀ x : ℂ × ℂ, ‖x.1‖ ≤ 1/2 → M.Char x → 1 - δ ≤ σ * inner ℝ e x.2 → p x = 1) ∧
      ∀ j : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ i, C ≤ N i →
        ‖(∑ L ∈ S, pathWeight M A (F i) (t i) (N i) (θ₁ i) (θ₂ i) p P z L) -
          ∑ L ∈ S.filter (fun L => L.Pairwise (· ≤ ·)),
            pathWeight M A (F i) (t i) (N i) (θ₁ i) (θ₂ i) p P z L‖ ≤ C * t i^j := by
  obtain ⟨p,hsm,hcomp,hcone,hfull⟩ := M.cone_symbol bg hσ hs.unit hδ
  refine ⟨p,hsm,hcomp,hcone,hfull,fun j => ?_⟩
  refine remove_bad N t ht
    (fun L i => pathWeight M A (F i) (t i) (N i) (θ₁ i) (θ₂ i) p P z L)
    (fun L => L.Pairwise (· ≤ ·)) j ?_ S
  intro L hL'
  exact physical_unordered M lee bg hb t N F θ₁ θ₂ ht hn htn hk hr hw hz hp hL hB hu hf hg
    hs hσ hlc h₁ h₂ h₃ hψ hj p hsm hcomp hcone P hP hsep L hL' z j


#print axioms pathWeight
#print axioms ordered_reduction
end Cone
end Helmholtz.Instability.P1HS

