import NextA3Graph

/-! Pick the same long operator for every real order in LongTail.
The reading is always tied to the full operator in the chosen slice.
The inverse family is fixed by the symbolic preparation. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open MeasureTheory Set Filter LongChain
open Helmholtz.HourD (Operators)
open Helmholtz.Data (Medium)
open Elliptic
open scoped Topology ContDiff

structure Route (T P V : Op) (N : ℕ) (R : Op → Op → ℝ → Prop)
    (extra : ℝ → Prop) (f : Plane → ℝ) (ρ γ h C : ℝ) (k : ℕ) where
  W : Op
  L : Fin N → Op
  slice : PatchSlice T P V W L h C
  admissible : extra C
  reading : ∀ j, R (slice.full j) W C
  decay : ∀ j, RapidAt f ρ γ (k:ℝ) h (L j)

def GoodAt (T P : ℝ → Op) (V : Op) (N : ℕ) (R : Op → Op → ℝ → Prop)
    (extra : ℝ → Prop) (f : Plane → ℝ) (ρ γ h C : ℝ) (k : ℕ) : Prop :=
  extra C ∧ ∃ (W : Op) (L : Fin N → Op), ∃ sl : PatchSlice (T h) (P h) V W L h C,
    (∀ j, R (sl.full j) W C) ∧ ∀ j, RapidAt f ρ γ (k:ℝ) h (L j)

variable {I κ : Type*} [PseudoMetricSpace κ] {N : ℕ} {ρ : ℝ}
    {F : κ → Plane → ℝ} {γ : κ → ℝ} {code : I → κ}
    {T P : ℝ → Op} {V : I → ℝ → Op} {R : I → ℝ → Op → Op → ℝ → Prop}
    {extra : I → ℝ → ℝ → Prop}

def Along (code : I → κ) (F : κ → Plane → ℝ) (γ : κ → ℝ) (ρ : ℝ)
    (T P : ℝ → Op) (V : I → ℝ → Op) (N : ℕ)
    (R : I → ℝ → Op → Op → ℝ → Prop) (extra : I → ℝ → ℝ → Prop) :=
  ∀ σ : ℝ → I, ∃ C₀ : ℝ, ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C : ℝ, C₀ ≤ C →
    GoodAt T P (V (σ h) h) N (R (σ h) h) (extra (σ h) h)
      (F (code (σ h))) ρ (γ (code (σ h))) h C k

theorem choose_family (G : Graph F γ ρ)
    (H : Along code F γ ρ T P V N R extra) :
    ∃ (C h₀ : ℝ) (W : I → ℝ → Op) (L : I → ℝ → Fin N → Op),
      0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ LongTail code G.space L ρ ∧
      (∀ i h, 0 < h → h < h₀ → extra i h C) ∧
      ∃ sl : ∀ i h, 0 < h → h < h₀ → PatchSlice (T h) (P h) (V i h) (W i h) (L i h) h C,
        ∀ i h (hh : 0 < h) (hs : h < h₀) j, R i h ((sl i h hh hs).full j) (W i h) C := by
  classical
  obtain ⟨C,h₀,k,hC,hh₀,h₁,ht,hg⟩ := diagonal_orders
    (Q:=fun i h C k => GoodAt T P (V i h) N (R i h) (extra i h)
      (F (code i)) ρ (γ (code i)) h C k) H
  have ha (i : I) (h : ℝ) (hh : 0 < h ∧ h < h₀) :
      Nonempty (Route (T h) (P h) (V i h) N (R i h) (extra i h)
        (F (code i)) ρ (γ (code i)) h C (k h)) := by
    obtain ⟨he,W,L,sl,hr,hk⟩ := hg i h hh.1 hh.2
    exact ⟨⟨W,L,sl,he,hr,hk⟩⟩
  let a := fun i h hh => Classical.choice (ha i h hh)
  let W := fun i h => if hh : 0 < h ∧ h < h₀ then (a i h hh).W else 0
  let L := fun i h => if hh : 0 < h ∧ h < h₀ then (a i h hh).L else 0
  have hs (i : I) (h : ℝ) (hh : 0 < h) (hu : h < h₀) :
      ∃ sl : PatchSlice (T h) (P h) (V i h) (W i h) (L i h) h C,
        ∀ j, R i h (sl.full j) (W i h) C := by
    have hw : W i h = (a i h ⟨hh,hu⟩).W := dif_pos ⟨hh,hu⟩
    have hl : L i h = (a i h ⟨hh,hu⟩).L := dif_pos ⟨hh,hu⟩
    rw [hw,hl]
    exact ⟨(a i h ⟨hh,hu⟩).slice,(a i h ⟨hh,hu⟩).reading⟩
  choose sl hsl using hs
  refine ⟨C,h₀,W,L,hC,hh₀,h₁,G.tail hh₀ h₁ ht ?_,?_,sl,hsl⟩
  · intro i h hh hu j
    simp only [L,dif_pos (show 0 < h ∧ h < h₀ from ⟨hh,hu⟩)]
    exact (a i h ⟨hh,hu⟩).decay j
  exact fun i h hh hu => (a i h ⟨hh,hu⟩).admissible

variable {S : Set Medium} {a b δ S₀ K k₀ d : ℝ} {D : Operators} {μ : Measure Plane}
    {U : Set (Plane → ℝ)} {ℓ : ℝ → ℂ} {φ : Plane → ℂ}
    {ι : Subtype (nearClass S δ) → κ}
    {A : Subtype (nearClass S δ) → ℝ → Op}
    {E : Subtype (nearClass S δ) → ℝ → Prop}

def ReadAt (D : Operators) (μ : Measure Plane) (a b : ℝ)
    (i : Subtype (nearClass S δ)) (h : ℝ) (Q W : Op) (C : ℝ) :=
  Nonempty (Reading D μ i.val Q W a b h C C)

def BandAt (D : Operators) (μ : Measure Plane) (U : Set (Plane → ℝ))
    (S₀ K k₀ d a b : ℝ) (E : Subtype (nearClass S δ) → ℝ → Prop)
    (i : Subtype (nearClass S δ)) (h C : ℝ) :=
  E i h ∧ PairBand D μ i.val U S₀ K k₀ d a b h C

theorem charts (G : Graph F γ ρ)
    (H : Along ι F γ ρ T P A N (ReadAt D μ a b)
      (BandAt D μ U S₀ K k₀ d a b E))
    (hr : ∀ h₀, 0 < h₀ → (∀ i h, 0 < h → h < h₀ → E i h) → RapidInverse A)
    (ht : SymbolOf T (fun ξ => ℓ ‖ξ‖)) (he : AnnularShell ℓ)
    (hs : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (ho : (0:Plane) ∉ tsupport φ)
    (hp : SymbolOf P φ) (hd : 0 < δ) (ha : 0 < a) (hb : a < b) :
    ∃ (C h₀ : ℝ) (X : Charts κ N S δ a b C h₀), 0 < C ∧ 0 < h₀ ∧
      X.Bands D μ U S₀ K k₀ d C ∧ Nonempty (X.Readings D μ C C) := by
  classical
  obtain ⟨C,h₀,W,L,hC,hh₀,_,hl,hx,sl,hsl⟩ := choose_family G H
  have hv := hr h₀ hh₀ (fun i h hh hu => (hx i h hh hu).1)
  let X : Charts κ N S δ a b C h₀ :=
    ⟨T,P,ℓ,φ,A,W,L,ι,G.space,G.w,-G.bound,G.bound,1/2,ρ,G.compact,G.continuous,
      by norm_num,G.bounds,G.rise,ht,he,hs,hk,ho,hp,hd,ha,hb,hC,hh₀,sl,hl,hv⟩
  exact ⟨C,h₀,X,hC,hh₀,fun i h hh hu => (hx i h hh hu).2,
    ⟨fun i h hh hu j => Classical.choice (hsl i h hh hu j)⟩⟩

end Helmholtz.Nontrapping.ShellGain.Late
end
