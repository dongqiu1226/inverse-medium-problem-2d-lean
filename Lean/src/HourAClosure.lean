import HourAOutcome
import HourAInverse

/-!
Collect a uniform family of short patches and actual cut rows. The
coefficient pair is a subtype throughout, so no data are needed for
pairs outside the chosen neighborhood. The diagonal supplies every
high-frequency bound used in the subsequent elliptic argument.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open Set MeasureTheory LongChain Causal
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.HourD (Operators ClassicalFacts PhysicalCuts media)
open Helmholtz.Data (Medium Forward)
open Helmholtz.Nontrapping.PhysicalPrior (Sobolev)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Concentration.Virial (Coefficient)
open Helmholtz.Nontrapping.EscapeGraph (Triple gain)
open scoped Real ContDiff

variable {κ : Type*} [PseudoMetricSpace κ] {N : ℕ}
    {S : Set Medium} {D : Operators} {H : Radial.Profile} {F : Forward}
    {G : Set (Plane → ℝ)} {a b S₀ d δ C A k₀ K M J h₀ P B R U ε τ : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {u : Shape} {f : FilterChoice (turn*ε)} {Ω : Set Plane}

structure Charts (κ : Type*) [PseudoMetricSpace κ] (N : ℕ) (S : Set Medium)
    (δ a b J h₀ : ℝ) where
  T : ℝ → Op
  P : ℝ → Op
  ℓ : ℝ → ℂ
  φ : Plane → ℂ
  V : Subtype (nearClass S δ) → ℝ → Op
  W : Subtype (nearClass S δ) → ℝ → Op
  L : Subtype (nearClass S δ) → ℝ → Fin N → Op
  code : Subtype (nearClass S δ) → κ
  Z : Set (Triple κ)
  w : κ → Plane → ℝ
  l : ℝ
  r : ℝ
  γ : ℝ
  radius : ℝ
  compact : IsCompact Z
  continuous : Continuous (Function.uncurry w)
  gap : 0 < γ
  bounds : ∀ i x, w i x ∈ Icc l r
  rise : ∀ p ∈ Z, 4*γ ≤ gain w p
  target : SymbolOf T (fun ξ => ℓ ‖ξ‖)
  shell : AnnularShell ℓ
  smooth : ContDiff ℝ ∞ φ
  support : HasCompactSupport φ
  annular : (0:Plane) ∉ tsupport φ
  input : SymbolOf P φ
  near : 0 < δ
  lower : 0 < a
  upper : a < b
  size : 0 < J
  scale : 0 < h₀
  slice : ∀ i h, 0 < h → h < h₀ → PatchSlice (T h) (P h) (V i h) (W i h) (L i h) h J
  tail : LongTail code Z L radius
  rapid : RapidInverse V

namespace Charts

variable (X : Charts κ N S δ a b J h₀)

def Bands (D : Operators) (μ : Measure Plane) (G : Set (Plane → ℝ)) (S₀ K k₀ d C : ℝ)
    (X : Charts κ N S δ a b J h₀) :=
  ∀ i : Subtype (nearClass S δ), ∀ h, 0 < h → h < h₀ →
    PairBand D μ i.val G S₀ K k₀ d a b h C

def Readings (D : Operators) (μ : Measure Plane) (P B : ℝ)
    (X : Charts κ N S δ a b J h₀) :=
  ∀ (i : Subtype (nearClass S δ)) h (hh : 0 < h) (hs : h < h₀) (j : Fin N),
    Reading D μ i.val ((X.slice i h hh hs).full j) (X.W i h) a b h P B

include X in
theorem assemble (e : X.Bands D μ G S₀ K k₀ d C) (hc : 0 ≤ C)
    (h : ∀ (i : Subtype (nearClass S δ)) h (hh : 0 < h) (hs : h < h₀),
      (X.slice i h hh hs).Measured (rawError D i.val) a b) :
    RowCap S D 1 2 ∧ RawBlock S D := by
  refine ⟨diagonal_band X.scale hc X.lower X.upper.le e X.near,?_⟩
  refine from_patches (W := X.W) X.code X.Z X.compact X.w X.continuous X.gap X.bounds X.rise
    X.target X.shell X.smooth X.support X.annular X.input X.near X.lower X.upper X.size
    X.scale ?_ X.tail X.rapid
  exact fun i t ht hs => ⟨X.slice i t ht hs,h i t ht hs⟩

include X in
theorem sobolev (c : ClassicalFacts H) (e : X.Bands D μ G S₀ K k₀ d C)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hp : 0 ≤ P) (hb : 0 ≤ B)
    (hr : 0 ≤ R) (hreg : ∀ x ∈ S, Sobolev (5/2) R x)
    (hx : ∀ x ∈ S, ∀ z, |x.n z| ≤ M)
    (ha : 0 ≤ A) (hs : SplitCost A)
    (hJ : measuredCost P a b B (2*replCost A K b C (3*R)) ≤ J)
    (r : X.Readings D μ P B) :
    RowCap S D 1 2 ∧ RawBlock S D := by
  refine X.assemble e hc ?_
  intro i h hh ht
  exact sobolev_slice (X.slice i h hh ht) c (e i h hh ht) hk hc hp hb hr
    (hreg _ i.property.1) (hreg _ i.property.2.1)
    (hx _ i.property.1) (hx _ i.property.2.1) ha hs hJ (r i h hh ht)

include X in
theorem lipschitz (c : ClassicalFacts H) (e : X.Bands D μ G S₀ K k₀ d C)
    (he : 0 < ε) (ha : 0 ≤ A) (hf : u.Compatible (turn*ε) f) (hΩ : IsCompact Ω)
    (hc : 1 ≤ C) (hK : K*b ≤ C) (hb : 0 ≤ B) (hp : 0 ≤ P)
    (ht : ∀ h, 0 < h → h < h₀ → Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.radius h ≤ 1/2)
    (hx : ∀ x ∈ S, Coefficient x.n U)
    (hfc : f.cost U ≤ C) (hraw : rawCost U ≤ A) (hε : (turn*ε)^(-1/4:ℝ) ≤ C)
    (hJ : correctedCost P a b B C τ A Ω ≤ J)
    (r : X.Readings D μ P B)
    (left : ∀ (i : Subtype (nearClass S δ)) h hh hs j,
      Arm D μ u f false i.val.1.n i.val.2.n τ h A C Ω (r i h hh hs j).χ (r i h hh hs j).M)
    (right : ∀ (i : Subtype (nearClass S δ)) h hh hs j,
      Arm D μ u f true i.val.2.n i.val.1.n τ h A C Ω (r i h hh hs j).χ (r i h hh hs j).M) :
    RowCap S D 1 2 ∧ RawBlock S D := by
  refine X.assemble e (zero_le_one.trans hc) ?_
  intro i h hh hs
  exact c11_slice (X.slice i h hh hs) c (e i h hh hs) he ha hf hΩ hc hK hb hp (ht h hh hs)
    (hx _ i.property.1) (hx _ i.property.2.1) hfc hraw hε hJ
    (r i h hh hs) (left i h hh hs) (right i h hh hs)

end Charts

open Filter Topology
open Helmholtz.HourD (BoundedCuts BandGains band_gains)
open Helmholtz.Paper.SmoothRows (sourcePrior flatInterior scaledEmbedding gainH2)
variable {Q h s t : ℝ} {χ : ℝ → ℝ} {m n : Plane → ℝ}

theorem mass_on_band (ha : 0 < a) (hh : 0 < h)
    (hl : s^2 ≤ a^2) (hu : b^2 ≤ t^2)
    (hχ : ∀ E ∈ Icc (a^2) (b^2), χ E = 1)
    (hm : ∀ E ∈ Icc (s^2) (t^2), χ E = 1 →
      ∀ x : Plane, ‖x‖ ≤ 2 → ‖D.r m (Real.sqrt E/h) x‖ ≤ B) :
    ∀ k ∈ Icc (a/h) (b/h), ∀ x : Plane, ‖x‖ ≤ 2 → ‖D.r m k x‖ ≤ B := by
  intro k hk
  have h₁ := (div_le_iff₀ hh).mp hk.1
  have h₂ := (le_div_iff₀ hh).mp hk.2
  have hp := ha.trans_le h₁
  have h₃ := pow_le_pow_left₀ ha.le h₁ 2
  have h₄ := pow_le_pow_left₀ hp.le h₂ 2
  have ht := hm ((k*h)^2) ⟨hl.trans h₃,h₄.trans hu⟩ (hχ _ ⟨h₃,h₄⟩)
  rwa [Real.sqrt_sq hp.le,mul_div_cancel_right₀ _ hh.ne'] at ht

theorem gains_on_band (hc : PhysicalCuts D G S₀) (hb : BoundedCuts D G S₀ k₀ K)
    (he : ∀ n ∈ G, Eligible d n) (hn : n ∈ G) (hm : m ∈ G)
    (ha : 0 < a) (hh : 0 < h) (hu : h ≤ 1) (ht : k₀ ≤ a/h)
    (hS : 4 < S₀)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hM : ∀ x, |n x| ≤ M) (hp : sourcePrior n m h Q)
    (hi : flatInterior 3 A) (hs : scaledEmbedding 3 P)
    (h₁ : s^2 ≤ a^2) (h₂ : b^2 ≤ t^2)
    (hχ : ∀ E ∈ Icc (a^2) (b^2), χ E = 1)
    (hrow : ∀ E ∈ Icc (s^2) (t^2), χ E = 1 →
      ∀ x : Plane, ‖x‖ ≤ 2 → ‖D.r m (Real.sqrt E/h) x‖ ≤ B) :
    BandGains D n m a b h 2 (Helmholtz.HourD.rowCost a B K
      (gainH2 A M b K (Helmholtz.Paper.SmoothRows.sourceCost Q K B a)) P) := by
  exact band_gains hc hb he hn hm ha hh hu ht (by norm_num) (by linarith)
    hB hQ hA hP hM hp (by norm_num; exact hi) (by norm_num; exact hs)
    (mass_on_band ha hh h₁ h₂ hχ hrow)

/-- Use a common upper bound for the two sides and for the later
cutoff estimates. The only h-dependent factor in the enlargement
is the explicitly known positive power from each column. -/
theorem promote_gains (hh : 0 < h) (hc : 0 ≤ C) (hle : C ≤ J)
    (hg : BandGains D n m a b h 2 C) : BandGains D n m a b h 2 J :=
  fun k hk => (hg k hk).mono hh hc hle

theorem paired_gains {p : MediumPair} {C' : ℝ}
    (hd : 0 < d) (hS : 2 < S₀) (hc : PhysicalCuts D G S₀)
    (hb : BoundedCuts D G S₀ k₀ K) (he : ∀ n ∈ G, Eligible d n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (ha : 0 < a) (hab : a ≤ b)
    (hh : 0 < h) (hs : h ≤ 1) (ht : k₀ ≤ a/h)
    (h₁ : p.1.n ∈ G) (h₂ : p.2.n ∈ G)
    (h₃ : smoothAt μ p.1.n h ∈ G) (h₄ : smoothAt μ p.2.n h ∈ G)
    (h₅ : C ∈ Icc 0 J) (h₆ : C' ∈ Icc 0 J)
    (hl : BandGains D p.1.n (smoothAt μ p.1.n h) a b h 2 C)
    (hr : BandGains D p.2.n (smoothAt μ p.2.n h) a b h 2 C') :
    PairBand D μ p G S₀ K k₀ d a b h J :=
  ⟨hc,hb,he,hμ,hS,hd,ha,hab,ht,hh,hs,h₁,h₂,h₃,h₄,
    promote_gains hh h₅.1 h₅.2 hl,promote_gains hh h₆.1 h₆.2 hr⟩

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
