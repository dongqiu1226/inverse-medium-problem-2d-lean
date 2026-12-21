import WFA2Physical
import WFA2Arc
import WFA2Classical
import WFA2Lift
import WaResolvent
import CnCorollary

/-!
Use one canonical family for the positive-axis measurement, the uniform
cutoff bounds and the entire lift (Lemmas 2.2 and 3.1). The estimates of
Proposition 3.3 and Corollary 3.1 then use the same physical map.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Radial.SignedGraf (Recurrence)
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic Helmholtz.Direct.Comparison
open Helmholtz.Direct.Interpolation Helmholtz.WaveWindow.Control
open Helmholtz.Paper.SmoothRows (cutResolvent)
namespace Helmholtz.WFA2

variable {H : Profile} {A Z : Set Medium} {S a B α K₀ : ℝ}

theorem common_cut (h : Nicholson H) (d : Relations H)
    (hG : FreeGreen H) (hl : Lippmann H) (hs : OutgoingHankel H)
    (hw : ClassicalGreen) (hd : HomogeneousUnique)
    (ha : 0 < a) (hS : 7 < S) (hA : ∀ n ∈ A, OriginalMedium n)
    (hlo : ∀ n ∈ A, ∀ x, a ≤ n x)
    (hZ : ∀ m ∈ Z, Eligible a m ∧ LocalThree m) (hc : LimitCompact A Z)
    (hp : PointwiseSolvable S (Z ∪ {n | OriginalMedium n})) :
    ∃ R : Medium → ℝ → Resolvent,
      AxisContinuity ∧
      (∀ n ∈ A, ∀ k : ℝ, 0 < k → Canonical (R n k) n k S) ∧
      (∀ n ∈ A, ∀ k : ℝ, 0 < k → cutResolvent (R n k) n k 7 7) ∧
      ∀ k₀ : ℝ, 0 < k₀ → ∃ C : ℝ, 0 ≤ C ∧ ResolventBound A R k₀ C := by
  have h₀ : OriginalMedium 1 := ⟨contDiff_const, fun _ ↦ zero_lt_one, fun _ _ ↦ rfl⟩
  have hfree : PointwiseSolvable S {1} := by
    intro m hm
    rw [Set.mem_singleton_iff] at hm
    subst m
    exact hp 1 (Or.inr h₀)
  have hS' : 3/2 < S := by linarith
  obtain ⟨G, hg⟩ := free_cut h d hG (disk_unique hd) hS' hfree
  obtain ⟨R, hr⟩ := canonical_family hp
  have he (n) (hn : n ∈ A) : Eligible a n :=
    ⟨(hA n hn).1, hlo n hn, fun x hx ↦ (hA n hn).2.2 _ (by linarith)⟩
  obtain ⟨P, hP⟩ := contrasts (A := A ∪ Z) (a := a)
    (fun n hn ↦ hn.elim (he n) (fun h' ↦ (hZ n h').1))
  have hr' (n) (hn : n ∈ A) := hr n (Or.inr (hA n hn))
  refine ⟨R, axis_of_family h d hl hG hs (disk_unique hd) hS' hg (R := R)
    (fun n hn ↦ hr n (Or.inr hn)), hr', ?_⟩
  exact resolvent_for_tests hw hd hg ha hS he hZ hc hP (fun n hn ↦ hp n (Or.inl hn)) hr'

theorem band_estimates (h : Nicholson H) (d : Relations H) (hr : Recurrence H)
    (hg : GrafFormula H) (hG : FreeGreen H) (hP : Herglotz) (hp : PoissonInteriorL2)
    (hl : Lippmann H) (hc : DirectLocal) (hs : OutgoingHankel H) (ho : ExteriorModes H)
    (hex : DiskExtension) (halg : DiskAlgebra) (hw : ClassicalGreen) (hd : HomogeneousUnique)
    (hα : 0 < α) (hα' : α < 1) (hK₀ : 0 < K₀) (hB : 0 ≤ B)
    (ha : 0 < a) (hS : 7 < S) (hA : ∀ n ∈ A, OriginalMedium n)
    (hlo : ∀ n ∈ A, ∀ x, a ≤ n x) (hb : ∀ n ∈ A, ∀ x, |n x-1| ≤ B)
    (hZ : ∀ m ∈ Z, Eligible a m ∧ LocalThree m) (hcompact : LimitCompact A Z)
    (hpoint : PointwiseSolvable S (Z ∪ {n | OriginalMedium n})) :
    (∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧ ∀ F : Forward, PhysicalMap A F →
    ∀ K : ℝ, K₀ ≤ K → ∀ N : ℕ, C₀*K ≤ (N:ℝ) → ∀ n ∈ A, ∀ m ∈ A,
      X n m (1/2) (c*N) ≤ C*(Real.exp (C*penalty K N)*deltaE F n m α K +
        Real.exp (-c*(N:ℝ))*negative n m)) ∧
    ∃ J C c c' : ℝ, 1 < J ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧
    ∀ F : Forward, PhysicalMap A F → ∀ K : ℝ, K₀ ≤ K →
    ∀ n ∈ A, ∀ m ∈ A, ∀ δ : ℝ, 0 < δ → deltaE F n m α K ≤ δ →
      J*K ≤ Q K (logError δ) →
      X n m (1/2) (2*c*Q K (logError δ)) ≤ C*Real.exp (-c'*Q K (logError δ)) := by
  obtain ⟨R,haxis,_,hR,hcut⟩ := common_cut h d hG hl hs hw hd ha hS hA hlo hZ hcompact hpoint
  have hhi (n) (hn : n ∈ A) (x) : n x ≤ B+1 := by
    linarith [(le_abs_self _).trans (hb n hn x)]
  obtain ⟨D,T,hD,hT,he,_⟩ := entire_from_tests hp distribution_unique hex ha
    (show 0 < B+1 by linarith) hA hlo hhi hR hcut
  constructor
  · exact proposition_3_3 h d hr hg hG hP hp hl hc hs ho circle_parseval root_division
      disk_maximum haxis hex l1_plancherel plane_inversion plane_plancherel halg
      hα hα' hK₀ hB hA hb hR hcut hD hT he
  · exact corollary_3_1 h d hr hg hG hP hp hl hc hs ho circle_parseval root_division
      disk_maximum haxis hex l1_plancherel plane_inversion plane_plancherel halg
      hα hα' hK₀ hB hA hb hR hcut hD hT he

#print axioms common_cut
#print axioms band_estimates
end Helmholtz.WFA2
end

