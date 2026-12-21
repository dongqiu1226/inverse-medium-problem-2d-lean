import HourDClosed
import HourDTotal

/-!
Lemma 2.2 on a closed family of coefficients. Construct R, V and the
global angular representatives once for all positive frequencies.
The constants, and only the constants, depend on the frequency floor.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology ComplexConjugate
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.WaveWindow.Control
open Helmholtz.Paper.SmoothRows (anglesOf RowFamily Total totalSolution cutResolvent agreesOn smoothAt)
open Helmholtz.Optimality.AngularParity.Disk (bessel)
namespace Helmholtz.HourD

/-- The real part of H₀⁽¹⁾ is the standard power series J₀. -/
def BesselNormalization (H : Profile) :=
  ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re

structure Operators where
  R : Medium → ℝ → Resolvent
  V : Medium → ℝ → Synthesis
  U : Medium → ℝ → Total
  r : Medium → ℝ → RowFamily

structure PhysicalCuts (D : Operators) (A : Set Medium) (S : ℝ) : Prop where
  inverse : ∀ m ∈ A, ∀ k : ℝ, 0 < k → Canonical (D.R m k) m k S
  total : ∀ m ∈ A, ∀ k : ℝ, 0 < k → totalSolution m k (D.U m k)
  angular : ∀ m ∈ A, ∀ k : ℝ, 0 < k → ∀ x, anglesOf (D.U m k) (D.r m k) x
  cut : ∀ m ∈ A, ∀ k : ℝ, 0 < k → CutTotal (D.V m k) (D.U m k) S

structure BoundedCuts (D : Operators) (A : Set Medium) (S k₀ C : ℝ) : Prop where
  nonneg : 0 ≤ C
  resolvent : ResolventBound A D.R k₀ C
  synthesis : SynthesisBound A D.V k₀ C
  jump : ∀ m ∈ A, ∀ k : ℝ, k₀ ≤ k → Jump (D.R m k) (D.V m k)
  restriction : ∀ m ∈ A, ∀ k : ℝ, k₀ ≤ k →
    ∀ d L : ℝ, d < S → L < S → cutResolvent (D.R m k) m k d L

variable {A : Set Medium} {a b S k₀ : ℝ} {H : Profile} {D : Operators}

theorem solvable_family (c : ClassicalFacts H) (ha : 0 < a) (hS : 3/2 < S)
    (he : ∀ n ∈ A, Eligible a n) : PointwiseSolvable S A := by
  intro n hn k hk
  obtain ⟨hd,hp,hf⟩ := he n hn
  obtain ⟨R,hr,_⟩ := canonical_exists c.nicholson c.relations c.green c.unique hd
    (fun x => ha.trans_le (hp x)) hf hk hS
  exact ⟨R,hr⟩

theorem choose_cuts (c : ClassicalFacts H) (ha : 0 < a) (hS : 3/2 < S)
    (he : ∀ n ∈ A, Eligible a n) : ∃ D, PhysicalCuts D A S := by
  obtain ⟨R,hR⟩ := WFA2.canonical_family (solvable_family c ha hS he)
  have h (n : Medium) (k : ℝ) :
      ∃ (V : Synthesis) (U : Total) (r : RowFamily), n ∈ A → 0 < k →
        totalSolution n k U ∧ (∀ x, anglesOf U r x) ∧ CutTotal V U S := by
    by_cases h : n ∈ A ∧ 0 < k
    · obtain ⟨V,U,r,ht⟩ := realized_total c h.2 hS (he n h.1) (hR n h.1 k h.2)
      exact ⟨V,U,r,fun _ _ => ht⟩
    exact ⟨0,0,0,fun hn hk => (h ⟨hn,hk⟩).elim⟩
  choose V U r h using h
  refine ⟨⟨R,V,U,r⟩,hR,?_,?_,?_⟩
  · exact fun m hm k hk => (h m k hm hk).1
  · exact fun m hm k hk => (h m k hm hk).2.1
  · exact fun m hm k hk => (h m k hm hk).2.2

theorem bounds_for_cuts (c : ClassicalFacts H) (hnorm : BesselNormalization H)
    (ha : 0 < a) (hS : 3/2 < S)
    (he : ∀ n ∈ A, Eligible a n ∧ LocalThree n) (hc : LimitCompact A A)
    (hd : PhysicalCuts D A S) (hk : 0 < k₀) :
    ∃ C : ℝ, BoundedCuts D A S k₀ C := by
  have hel (n) (h : n ∈ A) := (he _ h).1
  have hs := solvable_family c ha hS hel
  obtain ⟨P,hp⟩ := WFA2.contrasts (A := A ∪ A) (a := a)
    (fun n hn => hel n (hn.elim id id))
  have hvac : PointwiseSolvable S {1} := solvable_family c zero_lt_one hS
    (by rintro n hn; rw [mem_singleton_iff] at hn; subst n; exact unit_eligible)
  obtain ⟨G,hg⟩ := free_cut c.nicholson c.relations c.green (disk_unique c.unique) hS hvac
  have hw (k : ℝ) : ∃ W : Synthesis, 0 < k → FreeSynthesis W k S := by
    by_cases ht : 0 < k
    · obtain ⟨W,h⟩ := free_synthesis ht S
      exact ⟨W,fun _ => h⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose W hw using hw
  have ht (m) (hm : m ∈ A) (k : ℝ) (hl : k₀ ≤ k) : PhysicalTotal (D.V m k) m k S :=
    ⟨D.U m k,hd.total m hm k (hk.trans_le hl),hd.cut m hm k (hk.trans_le hl)⟩
  obtain ⟨B,C,hB,hC,hR,hV,hrest⟩ := lemma_2_2 (R := D.R) (V := D.V)
    c.integration c.unique herglotz c.relations c.nicholson hnorm c.green hg hw
    ha hk hS hel he hc hp hs (fun m hm k hl => hd.inverse m hm k (hk.trans_le hl)) ht
  refine ⟨max B C,hB.trans (le_max_left _ _),?_,?_,
    fun m hm k hl => (hrest m hm k hl).1,fun m hm k hl => (hrest m hm k hl).2⟩
  · intro m hm k hl
    exact (hR m hm k hl).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (hk.trans_le hl).le)
  intro m hm k hl
  exact (hV m hm k hl).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

theorem smooth_cuts {B : Set Data.Medium} {μ : Measure Plane}
    (c : ClassicalFacts H) (hnorm : BesselNormalization H) (ha : 0 < a) (hS : 3/2 < S)
    (hs : SmoothingFamily B a b μ) :
    ∃ (A : Set Medium) (δ : ℝ) (D : Operators), 0 < δ ∧ media B ⊆ A ∧
      (∀ m ∈ media B, ∀ h ∈ Ioc (0:ℝ) δ, smoothAt μ m h ∈ A) ∧
      (∀ m ∈ A, Eligible (min a 1/2) m) ∧ PhysicalCuts D A S ∧
      ∀ k₀ : ℝ, 0 < k₀ → ∃ C : ℝ, BoundedCuts D A S k₀ C := by
  obtain ⟨G,δ,hδ,h₁,h₂,ht,hc,he⟩ := hs
  have ha' : 0 < min a 1/2 := by positivity
  obtain ⟨D,hd⟩ := choose_cuts c ha' hS (fun m hm => (he m hm).1)
  exact ⟨G,δ,D,hδ,h₁.trans h₂,fun m hm => ht m (h₁ hm),fun m hm => (he m hm).1,
    hd,fun _ hk => bounds_for_cuts c hnorm ha' hS he hc hd hk⟩

#print axioms choose_cuts
#print axioms bounds_for_cuts
#print axioms smooth_cuts
end Helmholtz.HourD
end
