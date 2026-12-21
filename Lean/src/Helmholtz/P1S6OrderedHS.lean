import Helmholtz.P1S6OrderKernel

/-! Lemma 6.2, lines 2310–2332, 2434–2489. Class C. Uniform ordered reduction in angular Hilbert–Schmidt norm for the physical cone component. No upper bound on k is needed in this reduction. -/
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

theorem ordered_hs {κ : Type} [Countable κ] (basis : HilbertBasis κ ℂ (Waves arc)) (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (t N : I → ℝ) (F : I → LocalOp)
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
        ‖kernelMap arc basis (pathKernel M A (F i) (t i) (N i) p P z S) -
          kernelMap arc basis (pathKernel M A (F i) (t i) (N i) p P z
            (S.filter (fun L => L.Pairwise (· ≤ ·))))‖ ≤ 2*π*C*t i^j := by
  obtain ⟨p,hsm,hcomp,hcone,hfull,he⟩ := ordered_reduction M lee bg hb
    (fun q : I × Angle × Angle => t q.1) (fun q => N q.1) (fun q => F q.1)
    (fun q => q.2.1) (fun q => q.2.2) (fun q => ht q.1) (fun q => hn q.1)
    (fun q => htn q.1) hk hr hw hz hp hL hB hu (fun q => hf q.1) (fun q => hg q.1)
    hs hσ hδ hlc h₁ h₂ h₃ hψ hj P hP hsep z S
  refine ⟨p,hsm,hcomp,hcone,hfull,fun j => ?_⟩
  obtain ⟨C,hC,h⟩ := he j
  refine ⟨C,hC,fun i hi => ?_⟩
  let K₁ := pathKernel M A (F i) (t i) (N i) p P z S
  let K₂ := pathKernel M A (F i) (t i) (N i) p P z (S.filter (fun L => L.Pairwise (· ≤ ·)))
  have hp₀ : 0 ≤ C*t i^j := mul_nonneg (zero_le_one.trans hC) (pow_nonneg (ht i).le _)
  have hh : ‖K₁-K₂‖ ≤ C*t i^j := by
    refine (ContinuousMap.norm_le _ hp₀).mpr fun θ₂ => ?_
    refine (ContinuousMap.norm_le _ hp₀).mpr fun θ₁ => ?_
    exact h (i,θ₁,θ₂) hi
  rw [← map_sub]
  have hbound := kernel_bound arc basis (K₁-K₂)
  rw [arc_mass] at hbound
  exact hbound.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring))


#print axioms ordered_hs
end Cone
end Helmholtz.Instability.P1HS

