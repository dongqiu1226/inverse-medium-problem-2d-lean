import NextA3Charts
import NextA2Prepare

/-! Join the fixed parametrix, actual Gram measurements and the three
long-branch bounds at one scale before using the diagonal theorem. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory LongChain EscapeGraph
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.ShortSymbol (Symbol)
open Elliptic
open scoped ContDiff Topology

variable {N : ℕ} {B : Fin N → Symbol} {χ : ℝ → ℝ} {δ a b d l u L η C₀ C h ρ g : ℝ}
    {T P : ℝ → Op} {m n : Plane → ℝ} {f : Plane → ℝ}
    {S : Set Medium} {D : Operators} {μ : Measure Plane}
    {i : Subtype (nearClass S δ)} {k : ℕ}

/-- Every component of a patch shares the same right multiplication. -/
def Observed (B : Fin N → Symbol) (χ : ℝ → ℝ) (m n : Plane → ℝ)
    (D : Operators) (μ : Measure Plane) (i : Subtype (nearClass S δ)) (a b h C : ℝ)
    (A : Fin N → Op) : Prop :=
  ∃ (W : Op) (full Q : Fin N → Op), ActsBy W (Arc.gramWeight m n) ∧
    integralRep (∑ j, Q j) (Arc.outputKernel B χ m n h) ∧
    (∀ j, ReadAt D μ a b i h (full j) W C) ∧
    ∀ j, ‖(full j - A j)-Q j‖ ≤ C*h^(3/4:ℝ)

theorem good (p : Arc.Prepared T P B χ l u L η C₀)
    (hh : 0 < h) (hs : h ≤ 1) (hc : C₀ ≤ C) (he : Arc.EligiblePair m n l u L η)
    {extra : ℝ → Prop} (hx : extra C) {A : Fin N → Op}
    (ho : Observed B χ m n D μ i a b h C A)
    (hb : ∀ j, ‖A j‖ ≤ C) (hl : ∀ j, ‖A j - (A j).comp (P h)‖ ≤ C*h)
    (ht : ∀ j, RapidAt f ρ g (k:ℝ) h (A j)) :
    GoodAt T P (p.V m n h) N (ReadAt D μ a b i h) extra f ρ g h C k := by
  obtain ⟨W,full,Q,hw,hq,hr,hshort⟩ := ho
  obtain ⟨sl,hfull,_⟩ := p.patch hh hs hc he hw hq hshort hb hl
  refine ⟨hx,W,A,sl,?_,ht⟩
  rw [hfull]
  exact hr

variable {κ : Type*} [PseudoMetricSpace κ] {S₀ K k₀ : ℝ}
    {F : κ → Plane → ℝ} {γ : κ → ℝ} {code : Subtype (nearClass S δ) → κ}
    {U : Set (Plane → ℝ)} {ℓ : ℝ → ℂ} {φ : Plane → ℂ}

theorem measured_charts (G : Graph F γ ρ) (p : Arc.Prepared T P B χ l u L η C₀)
    (M N' : Subtype (nearClass S δ) → ℝ → Plane → ℝ)
    (ht : SymbolOf T (fun ξ => ℓ ‖ξ‖)) (he : AnnularShell ℓ)
    (hs : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (ho : (0:Plane) ∉ tsupport φ)
    (hp : SymbolOf P φ) (hd : 0 < δ) (ha : 0 < a) (hb : a < b)
    (H : ∀ σ : ℝ → Subtype (nearClass S δ), ∃ c : ℝ, ∀ k : ℕ,
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C : ℝ, c ≤ C →
        let i := σ h
        let m := M i h
        let n := N' i h
        Arc.EligiblePair m n l u L η ∧ PairBand D μ i.val U S₀ K k₀ d a b h C ∧
        ∃ A : Fin N → Op, Observed B χ m n D μ i a b h C A ∧
        (∀ j, ‖A j‖ ≤ C) ∧ (∀ j, ‖A j - (A j).comp (P h)‖ ≤ C*h) ∧
        ∀ j, RapidAt (F (code i)) ρ (γ (code i)) (k:ℝ) h (A j)) :
    ∃ (C h₀ : ℝ) (X : Charts κ N S δ a b C h₀), 0 < C ∧ 0 < h₀ ∧
      X.Bands D μ U S₀ K k₀ d C ∧ Nonempty (X.Readings D μ C C) := by
  let E := fun i h => Arc.EligiblePair (M i h) (N' i h) l u L η
  refine charts (A:=fun i h => p.V (M i h) (N' i h) h) (ι:=code) (E:=E) G ?_
    (fun _ hh hu => p.rapid (m:=M) (n:=N') hh hu) ht he hs hk ho hp hd ha hb
  intro σ
  obtain ⟨c,hc⟩ := H σ
  refine ⟨max C₀ c,?_⟩
  intro k
  filter_upwards [self_mem_nhdsWithin,hc k,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))]
    with h hh hg hsmall C hC
  obtain ⟨h₁,h₂,A,h₃,h₄,h₅,h₆⟩ := hg C ((le_max_right _ _).trans hC)
  exact good p hh (show h < 1 from hsmall).le ((le_max_left _ _).trans hC) h₁
    ⟨h₁,h₂⟩ h₃ h₄ h₅ h₆

#print axioms measured_charts
end Helmholtz.Nontrapping.ShellGain.Late
end
