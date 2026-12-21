import HourDLipschitz
import HourDSobolev

/-!
The compact set used by Lemma 2.2 is a set of limits of the original
coefficients. Each limit inherits the metric class by the Lipschitz or
Fatou argument. Lemma 2.1 is applied at the limit, prior to taking a
neighborhood. This works for the empty family as well.
-/
noncomputable section
open Set Filter
open scoped Topology Real
open Helmholtz.Data (Medium Plane)
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.WaveWindow.Control
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
namespace Helmholtz.HourD

variable {A : Set Medium} {a b B L M : ℝ}

/-- A quantitative first derivative bound from the support and a modulus
of continuity of the first derivative. -/
theorem derivative_cap {u : Medium} (hL : 0 ≤ L)
    (hh : ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ L*‖x-y‖^(1/4:ℝ))
    (x : Plane) : ‖fderiv ℝ u.n x‖ ≤ L*(3:ℝ)^(1/4:ℝ) := by
  rcases le_or_gt ‖x‖ 1 with hx|hx
  · let y : Plane := (2:ℝ) • Acoustic.direction 0
    have hy : ‖y‖ = 2 := by simp [y,norm_smul,Acoustic.unit_direction]
    have hu := hh x y
    rw [(exterior u).deriv (show 1 < ‖y‖ by linarith),sub_zero] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (by linarith [norm_sub_le x y]) (by norm_num)) hL)
  rw [(exterior u).deriv hx,norm_zero]
  positivity

def limits (A : Set Medium) (a b : ℝ) : Set (Plane → ℝ) :=
  {m | ContDiff ℝ 1 m ∧ (∀ x, a ≤ m x ∧ m x ≤ b) ∧
    ∃ u : ℕ → Medium, (∀ i, u i ∈ A) ∧ convergesC1 (fun i => (u i).n) m}

theorem compact_limits (ha : 0 < a) (hb : ∀ u ∈ A, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hL : 0 ≤ L)
    (hd : ∀ u ∈ A, ContDiff ℝ 1 u.n)
    (hh : ∀ u ∈ A, ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ L*‖x-y‖^(1/4:ℝ)) :
    LimitCompact (media A) (limits A a b) := by
  intro f hf
  have hu (i : ℕ) : ∃ u ∈ A, u.n = f i := hf i
  choose u hu he using hu
  obtain ⟨φ,m,hφ,hm,hb',ht⟩ := extract ha hb (by positivity) hL hd
    (fun u h => derivative_cap hL (hh u h)) hh u hu
  refine ⟨φ,hφ,m,⟨hm,hb',u ∘ φ,fun i => hu (φ i),ht⟩,?_⟩
  intro ε hε
  filter_upwards [ht ε hε] with i hi
  intro x _
  change |f (φ i) x - m x| ≤ ε ∧ ‖fderiv ℝ (f (φ i)) x - fderiv ℝ m x‖ ≤ ε
  rw [← he]
  exact hi x

theorem from_limits (ha : 0 < a) (hb : ∀ u ∈ A, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hL : 0 ≤ L)
    (hd : ∀ u ∈ A, ContDiff ℝ 1 u.n)
    (hh : ∀ u ∈ A, ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ L*‖x-y‖^(1/4:ℝ))
    (hl : ∀ m ∈ limits A a b, LocalThree m) : Geometry A := by
  refine ⟨a,|b|+1,limits A a b,ha,by positivity,?_,?_,compact_limits ha hb hL hd hh⟩
  · intro u hu
    refine ⟨hd _ hu,fun x => (hb u hu x).1,?_⟩
    intro x
    exact abs_le.mpr ⟨by linarith [abs_nonneg b,u.pos x],
      by linarith [(hb u hu x).2,le_abs_self b]⟩
  · intro m hm
    obtain ⟨hd',hb',u,hu,ht⟩ := hm
    have hf := flat_limit ht
    exact ⟨⟨hd',fun x => (hb' x).1,fun x hx => hf x (by linarith)⟩,
      hl _ ⟨hd',hb',u,hu,ht⟩⟩

theorem geometry_c11 (o : OpticalFacts) (ha : 0 < a)
    (hb : ∀ u ∈ A, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ A, C11 M u) (hn : Escapes A) : Geometry A := by
  have hj (u) (hu : u ∈ A) := raw_lip hM (hp u hu)
  refine from_limits ha hb (show 0 ≤ 6*M by positivity) (fun u hu => (hj u hu).1)
    (fun u hu => (hj u hu).holder hM (exterior u)) ?_
  rintro m ⟨hd,hb',u,hu,ht⟩
  have he : JetLip M m := JetLip.limit hd (fun i => hj _ (hu i)) ht
  exact local_three (o.local_potential ha hb' (flat_limit ht) he.metric hn hd hu ht)

theorem geometry_h52 (o : OpticalFacts) (ha : 0 < a)
    (hb : ∀ u ∈ A, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (_hM : 0 ≤ M) (hp : ∀ u ∈ A, Sobolev (5/2) M u) (hn : Escapes A) : Geometry A := by
  obtain ⟨L,hL,h⟩ := sobolev_jets o M
  refine from_limits ha hb hL.le (fun u hu => (h u (hp u hu)).1)
    (fun u hu => (h u (hp u hu)).2) ?_
  rintro m ⟨hd,hb',u,hu,ht⟩
  have he := sobolev_limit hd.continuous (fun i x => (hb _ (hu i) x).2) ht
    (fun i => hp _ (hu i))
  exact local_three (o.local_potential ha hb' (flat_limit ht) he hn hd hu ht)

#print axioms geometry_c11
#print axioms geometry_h52
end Helmholtz.HourD
end
