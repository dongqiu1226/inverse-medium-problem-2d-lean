import NextA3Arms
import HourAPhysical

/-! Apply the correction before diagonal selection. At this point both
directions still have the very same spectral rows as the Gram reading.
The comparison bandwidth and its cost may depend on the reference cell,
but neither depends on the requested order of the long-time tail. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set MeasureTheory Filter LongChain Causal Elliptic
open scoped Real Topology
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators ClassicalFacts)
open Helmholtz.Concentration.Virial (Coefficient)
open Helmholtz.ShortSymbol (Symbol)

variable {a b h S K k₀ C d A ε T U c l r J η C₀ δ E γ : ℝ}
    {D : Operators} {Y : Radial.Profile} {G : Set (Plane → ℝ)}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {Z : Set Medium}
    {i : Subtype (nearClass Z δ)} {N : ℕ} {B : Fin N → Symbol}
    {m n : ℝ → Plane → ℝ} {u : Shape} {F : FilterChoice (turn*ε)}
    {χ : ℝ → ℝ} {Q P : ℝ → Op} {L : Fin N → Op} {k : ℕ} {g : Plane → ℝ}

def Score (D : Operators) (a b : ℝ) (i : Subtype (nearClass Z δ)) (h : ℝ)
    (R W : Op) (C : ℝ) :=
  ∀ v, realTest v →
    ‖R (W v)‖ ≤ C*Real.sqrt h*(Helmholtz.Nontrapping.window (rawError D i.val v) a b h + qNorm v)

def Dual (D : Operators) (μ : Measure Plane) (F : FilterChoice (turn*ε)) (u : Shape)
    (m n : ℝ → Plane → ℝ) (p : MediumPair) (B : Symbol)
    (S a b T h A C : ℝ) (χ : ℝ → ℝ) :=
  Direction D μ F u false m n p.1.n p.2.n B S a b T h A C χ ∧
  Direction D μ F u true n m p.2.n p.1.n B S a b T h A C χ

set_option maxHeartbeats 1200000 in
theorem corrected (p : Arc.Prepared Q P B χ l r J η C₀)
    (c₀ : ClassicalFacts Y) (e : PairBand D μ i.val G S K k₀ d a b h c)
    (he : 0 < ε) (ha : 0 ≤ A) (hf : u.Compatible (turn*ε) F)
    (hc : 1 ≤ c) (hK : K*b ≤ c) (hE : 0 ≤ E) (ht : radius h ≤ 1/2)
    (hx : Coefficient i.val.1.n U) (hy : Coefficient i.val.2.n U)
    (hfc : F.cost U ≤ c) (hraw : rawCost U ≤ A) (hε : (turn*ε)^(-1/4:ℝ) ≤ c)
    (hJ : correctedCost E a b E c T A disk ≤ C)
    (hp : C₀ ≤ C) (hec : E ≤ C) (hm : Arc.EligiblePair (m h) (n h) l r J η)
    (ho : Early.StrongObserved S B χ (m h) (n h) D μ i a b h E L)
    (harms : ∀ j, Dual D μ F u m n i.val (B j) S a b T h A c χ)
    (hb : ∀ j, ‖L j‖ ≤ C) (hl : ∀ j, ‖L j - (L j).comp (P h)‖ ≤ C*h)
    (hr : ∀ j, RapidAt g 2 γ (k:ℝ) h (L j)) :
    GoodAt Q P (p.V (m h) (n h) h) N (Score D a b i h)
      (fun _ => Arc.EligiblePair (m h) (n h) l r J η) g 2 γ h C k := by
  classical
  obtain ⟨W,full,R,hw,hq,hread,hshort⟩ := ho
  have hh := e.pos
  obtain ⟨sl,hfull,_⟩ := p.patch e.pos e.small hp hm hw hq
    (fun j => (hshort j).trans (mul_le_mul_of_nonneg_right hec (by positivity))) hb hl
  refine ⟨hm,W,L,sl,?_,hr⟩
  rw [← hfull] at hread
  choose reading z w hz hmeasure using hread
  have hleft (j : Fin N) : Nonempty
      (Arm D μ u F false i.val.1.n i.val.2.n T h A c disk (reading j).χ (reading j).M) := by
    rw [hz j]
    exact (harms j).1 (z j) (w j) _ (hmeasure j)
  have hright (j : Fin N) : Nonempty
      (Arm D μ u F true i.val.2.n i.val.1.n T h A c disk (reading j).χ (reading j).M) := by
    rw [hz j]
    exact (harms j).2 (w j) (z j) _ (hmeasure j)
  exact c11_slice sl c₀ e he ha hf (isCompact_closedBall _ _) hc hK hE hE ht hx hy
    hfc hraw hε hJ reading (fun j => Classical.choice (hleft j))
      (fun j => Classical.choice (hright j))

end Helmholtz.Nontrapping.ShellGain.Late
end
