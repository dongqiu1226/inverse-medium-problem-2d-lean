import B8Unified

noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Set Filter MeasureTheory Metric
open Helmholtz.Data Helmholtz.P1S5Flow
open scoped ContDiff
set_option maxHeartbeats 2200000

def jets (n : Plane → ℝ) (j : ℕ) :=
  Set.range (fun x => ‖iteratedFDeriv ℝ j (fun z => n z - 1) x‖)

/-- Include the diagonal with quotient zero. This does not affect the
Hölder seminorm and makes nonemptiness automatic. -/
def slopes (n : Plane → ℝ) (l : ℕ) (β : ℝ) :=
  Set.range (fun p : Plane × Plane =>
    ‖iteratedFDeriv ℝ l (fun z => n z - 1) p.1 -
      iteratedFDeriv ℝ l (fun z => n z - 1) p.2‖ / ‖p.1-p.2‖^β)

/-- Raw coefficients only. Explicit boundedness excludes the convention
that the real supremum of an unbounded set is zero. -/
def paperBall (l : ℕ) (β ε : ℝ) : Set (Plane → ℝ) :=
  {n | tsupport (fun z => n z - 1) ⊆ closedBall 0 (1/2) ∧
    ContDiff ℝ l (fun z => n z - 1) ∧
    (∀ j ≤ l, BddAbove (jets n j)) ∧ BddAbove (slopes n l β) ∧
    (∑ j ∈ Finset.range (l+1), sSup (jets n j)) + sSup (slopes n l β) ≤ ε}

variable {l : ℕ} {β ε : ℝ} {n : Plane → ℝ}

theorem paper_of_small {a : Medium} (ha : a ∈ smallClass l β ε) :
    a.n ∈ paperBall l β ε := by
  obtain ⟨hs,hc,B,D,hD,hcost,hj,hd⟩ := ha
  have upper (j) (h : j ≤ l) : B j ∈ upperBounds (jets a.n j) := by
    rintro _ ⟨x,rfl⟩
    exact hj j h x
  have slope : D ∈ upperBounds (slopes a.n l β) := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    dsimp only
    by_cases h : x = y
    · subst y; simpa using hD
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) β)).mpr (hd x y)
  refine ⟨hs,hc,fun j h => ⟨_,upper j h⟩,⟨_,slope⟩,le_trans (add_le_add ?_ ?_) hcost⟩
  · exact Finset.sum_le_sum fun j hj' => csSup_le (Set.range_nonempty _)
      (upper j (Nat.le_of_lt_succ (Finset.mem_range.mp hj')))
  exact csSup_le (Set.range_nonempty _) slope

theorem paper_realized (hε : ε < 1) (hn : n ∈ paperBall l β ε) :
    ∃ a ∈ smallClass l β ε, a.n = n := by
  obtain ⟨hs,hc,hj,hd,hcost⟩ := hn
  let D := sSup (slopes n l β)
  have hD : 0 ≤ D := by
    have hz : (0:ℝ) ∈ slopes n l β := ⟨(0,0),by simp⟩
    exact le_csSup hd hz
  have jet (j : ℕ) (h : j ≤ l) (x : Plane) :
      ‖iteratedFDeriv ℝ j (fun z => n z - 1) x‖ ≤ sSup (jets n j) :=
    le_csSup (hj j h) ⟨x,rfl⟩
  have hsum : sSup (jets n 0) ≤ ∑ j ∈ Finset.range (l+1), sSup (jets n j) :=
    Finset.single_le_sum (f := fun j => sSup (jets n j))
      (fun j h => (norm_nonneg _).trans (jet j (Nat.le_of_lt_succ (Finset.mem_range.mp h)) 0))
      (Finset.mem_range.mpr (Nat.succ_pos _))
  have hp (x : Plane) : 0 < n x := by
    have h := (jet 0 (Nat.zero_le _) x).trans
      (hsum.trans ((le_add_of_nonneg_right hD).trans hcost))
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1]
  have hcont : Continuous n := by
    have aux : Continuous (fun z => (n z - 1) + 1) := hc.continuous.add continuous_const
    simpa only [sub_add_cancel] using aux
  obtain ⟨a,rfl⟩ := Helmholtz.P1S5Flow.bundle hcont hp hs
  refine ⟨a,⟨hs,hc,fun j => sSup (jets a.n j),D,hD,hcost,jet,?_⟩,rfl⟩
  intro x y
  by_cases h : x = y
  · subst y
    rw [sub_self,norm_zero]
    exact mul_nonneg hD (Real.rpow_nonneg (norm_nonneg _) _)
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) β)).mp
    (le_csSup hd ⟨(x,y),rfl⟩)

theorem paper_image (hε : ε < 1) :
    Medium.n '' smallClass l β ε = paperBall l β ε := by
  ext n
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact paper_of_small ha
  exact paper_realized hε

#print axioms paper_image

open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Main (SimpleStability)

/-- Every raw coefficient has a unique representative. This lets us use
one fixed acoustic experiment on the whole Hölder ball. -/
theorem paper_unique (hε : ε < 1) (hn : n ∈ paperBall l β ε) :
    ∃! a : Medium, a ∈ smallClass l β ε ∧ a.n = n := by
  obtain ⟨a,ha,rfl⟩ := paper_realized hε hn
  refine ⟨a,⟨ha,rfl⟩,?_⟩
  rintro b ⟨_,he⟩
  exact Helmholtz.P1S5Prior.medium_eq he

def SharpPrior (F : Forward) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ (j : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
    5 ≤ (j:ℝ)+β → 0 < ε → ε ≤ η →
    SimpleFamily (smallClass j β ε) ∧ ForwardProblem (smallClass j β ε) F ∧
    Medium.n '' smallClass j β ε = paperBall j β ε ∧
    (∀ n ∈ paperBall j β ε, ∃! a : Medium, a ∈ smallClass j β ε ∧ a.n = n) ∧
    UpperRates (smallClass j β ε) F ((j:ℝ)+β) ∧
    ∀ D b : ℝ, 0 < D → 0 < b → OptimalRates j β ε D b

theorem sharp_prior {H : Radial.Profile} {F : Forward}
    (c : ClassicalFacts H) (simple : SimpleStability F)
    (low : ∃ η : ℝ, 0 < η ∧ ∀ (j : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
      5 ≤ (j:ℝ)+β → 0 < ε → ε ≤ η →
      SimpleFamily (smallClass j β ε) ∧ ForwardProblem (smallClass j β ε) F ∧
      ∀ D b : ℝ, 0 < D → 0 < b → LowerRates j β ε D b) :
    SharpPrior F := by
  obtain ⟨η,hη,h⟩ := low
  refine ⟨min η (1/2),lt_min hη (by norm_num),min_le_right _ _,?_⟩
  intro j β ε hb hv hm he hh
  obtain ⟨hη',hhalf⟩ := le_min_iff.mp hh
  have hsmall : ε < 1 := by linarith
  obtain ⟨hs,hf,lower⟩ := h j β ε hb hv hm he hη'
  have upper := ((simple j β hb hv hm).1 (smallClass j β ε) ε he.le small_regular hs.2).1
  exact ⟨hs,hf,paper_image hsmall,fun _ hn => paper_unique hsmall hn,upper,
    fun D b hD hd => full_brackets c hm hb hv he hf upper (lower D b hD hd)⟩

#print axioms sharp_prior

end Helmholtz.Simple.Diff.LowerAudit
end
