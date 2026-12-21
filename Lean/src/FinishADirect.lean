import NextD1Stability
import CnIntrinsicGraf
import NextA2Optics

/-! Independent statements of §2. The compact limit set need not
contain the original coefficients. In the two places where a choice
is needed we use the union for the contrasts and only the limit set
for the limiting uniqueness argument. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.WaveWindow.Control
open Helmholtz.HourD
namespace Helmholtz.Main.SectionTwo

variable {H : Profile} {S : Set Data.Medium} {A Z : Set Medium} {a B L k₀ : ℝ}

open Helmholtz.Concentration.Virial Helmholtz.Concentration.Shortening.Rounding.Coarse in
theorem flow (o : CoreOptics) {m : Data.Plane → ℝ} {b : ℝ}
    (ha : 0 < a) (hp : ∀ x, a ≤ m x) (hb : ∀ x, m x ≤ b)
    (hf : flatOutside m 1) (h : MetricClass m B) :
    MetricFlow m ∧ CompleteFlow m ∧ (Nontrapping m → LocalPotential m) := by
  have d := o.expand
  exact lemma_2_1 d.peano d.shortening d.tube d.inversion d.plancherel
    d.partialFourier d.derivative d.convolution d.mollifier d.embedding.single d.composition
    ha hp hb hf h

theorem bounded (c : ClassicalFacts H) (hnorm : BesselNormalization H)
    (ha : 0 < a) (hS : 3/2 < L)
    (hel : ∀ n ∈ A, Eligible a n) (he : ∀ n ∈ Z, Eligible a n ∧ LocalThree n)
    (hc : LimitCompact A Z) {D : Operators} (hd : PhysicalCuts D A L) (hk : 0 < k₀) :
    ∃ C : ℝ, BoundedCuts D A L k₀ C := by
  have hs := solvable_family c ha hS (fun m hm => (he m hm).1)
  obtain ⟨P,hp⟩ := WFA2.contrasts (A := A ∪ Z) (a := a)
    (fun n hn => hn.elim (hel n) (fun hm => (he n hm).1))
  have hvac : PointwiseSolvable L {1} := solvable_family c zero_lt_one hS
    (by rintro n hn; rw [mem_singleton_iff] at hn; subst n; exact unit_eligible)
  obtain ⟨G,hg⟩ := free_cut c.nicholson c.relations c.green (disk_unique c.unique) hS hvac
  have hw (k : ℝ) : ∃ W : Synthesis, 0 < k → FreeSynthesis W k L := by
    by_cases ht : 0 < k
    · obtain ⟨W,h⟩ := free_synthesis ht L
      exact ⟨W,fun _ => h⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose W hw using hw
  have ht (m) (hm : m ∈ A) (k : ℝ) (hl : k₀ ≤ k) : PhysicalTotal (D.V m k) m k L :=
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

theorem cuts (c : ClassicalFacts H) (hj : BesselNormalization H)
    (g : Geometry S) (hL : 3/2 < L) :
    ∃ D, PhysicalCuts D (media S) L ∧ ∀ k₀ : ℝ, 0 < k₀ →
      ∃ C, BoundedCuts D (media S) L k₀ C := by
  obtain ⟨a,B,Z,ha,_,hS,hZ,hc⟩ := g
  have he : ∀ n ∈ media S, Eligible a n := by
    rintro _ ⟨n,hn,rfl⟩
    exact ⟨(hS n hn).1,(hS n hn).2.1,fun x hx => n.exterior x (by linarith)⟩
  obtain ⟨D,hD⟩ := choose_cuts c ha hL he
  exact ⟨D,hD,fun _ hk => bounded c hj ha hL he hZ hc hD hk⟩

open Helmholtz.Direct.Acoustic in
theorem comparison (c : ClassicalFacts H) (hk₀ : 0 < k₀) :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, k₀ ≤ k → ∀ (F : Forward) (n m : Medium) (u v : TotalField),
      OriginalMedium n → OriginalMedium m → Physical F n k u → Physical F m k v →
      error F n m k ≤ C*nearError k u v) ∧
    (∀ a b L : ℝ, 1 < a → a < b → 0 < L → ∃ C : ℝ, 0 < C ∧
      ∀ k : ℝ, 0 < k → ∀ z : Plane, ‖z‖ ≤ 1 → ∀ j : ℤ, a*k < (j.natAbs:ℝ) →
      ‖normalized (kernelLine H k b z) j‖ ≤ C * (k+j.natAbs:ℝ)^(-L)) := by
  exact lemma_2_3 c.nicholson c.relations c.exterior WFA2.circle_parseval
    c.localSource c.graf hk₀

#print axioms flow
#print axioms cuts
#print axioms comparison
end Helmholtz.Main.SectionTwo
end
