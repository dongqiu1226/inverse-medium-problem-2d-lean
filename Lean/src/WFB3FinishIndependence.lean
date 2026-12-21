import WFB3FinishCanonical
import FinishB4Consequences

/-! The constants in the simple case are common to all choices of
physical forward map. The comparison uses no uniqueness statement
about the inverse problem. Only the direct problem is used here. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open Set Filter
open scoped ContDiff
open Helmholtz.Data Helmholtz.HourD Helmholtz.Interfaces
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.P1S5Flow (smallClass)
set_option maxHeartbeats 2400000

variable {S : Set Medium} {F G : Forward} {m K C δ D c U V Z : ℝ}

theorem Agrees.transfer_cost (h : Agrees S F G) (p : BothCosts S F m C) :
    BothCosts S G m C := by
  intro K hK a ha b hb
  obtain ⟨hs,hm⟩ := p K hK a ha b hb
  have hk : 0 < K := by linarith
  constructor
  · intro k ht
    rw [← h.error ha hb ((half_pos hk).trans_le ht.1)]
    exact hs k ht
  intro δ hd he
  apply hm δ hd
  rwa [onMean,h.average ha hb hk]

theorem Agrees.transfer_optimal (h : Agrees S F G) {J : Medium → Medium → ℝ}
    (hK : 0 < K) (p : PaperOptimal S F J K δ D m c U V Z) :
    PaperOptimal S G J K δ D m c U V Z := by
  have hi : Data.band K ⊆ Ioi 0 := fun _ ht => (half_pos hK).trans_le ht.1
  have hs (k : ℝ) (hk : k ∈ Data.band K) :
      Data.omega S F J {k} δ = Data.omega S G J {k} δ :=
    h.omega (singleton_subset_iff.mpr (hi hk)) J δ
  have ht := h.omega hi J δ
  obtain ⟨⟨pa,pb,pc⟩,pd⟩ := p
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [← ht]
    exact pa
  · rw [← h.mean_modulus hK J δ]
    exact pb
  · intro hd k hk
    rw [← hs k hk]
    exact pc hd k hk
  intro hd k hk
  rw [← ht,← hs k hk]
  exact pd hd k hk

theorem Agrees.transfer_sharp (h : Agrees S F G) (p : SharpRates S F m) :
    SharpRates S G m := by
  obtain ⟨q,hh⟩ := p
  refine ⟨q,?_⟩
  intro D d hD hd
  obtain ⟨c,hc,hp⟩ := hh D d hD hd
  refine ⟨c,hc,?_⟩
  filter_upwards [hp,eventually_gt_atTop (0:ℝ)] with K hk ht
  intro δ hδ hu
  obtain ⟨h₂,hsup⟩ := hk δ hδ hu
  exact ⟨h.transfer_optimal ht h₂,h.transfer_optimal ht hsup⟩

/-- Simplicity and positivity of every C² limit in the paper. -/
def SimpleLimits (S : Set Medium) :=
  ∀ (u : ℕ → Medium) (g : Plane → ℝ), (∀ i, u i ∈ S) → ContDiff ℝ 2 g →
    (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ j : ℕ, j ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ j (u i).n x - iteratedFDeriv ℝ j g x‖ < η) →
    ∃ n : Medium, n.n = g ∧ SimpleDisc n 1

theorem family_of_limits {β M : ℝ} {l : ℕ} (hb : 0 < β) (hv : β ≤ 1)
    (hm : 5 ≤ (l:ℝ)+β) (h : S ⊆ regular l β M) (hs : SimpleLimits S) :
    SimpleFamily S :=
  ⟨Smoothing.regular_class hb hv hm (lt_of_lt_of_le zero_lt_one (le_max_left 1 M))
    (h.trans (Smoothing.increase (le_max_right 1 M))),hs⟩

theorem physical_restrict {β M : ℝ} {l : ℕ} (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β)
    (h : S ⊆ regular l β M) (f : ForwardProblem differentiableMedia F) :
    ForwardProblem S F := by
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  exact fun n hn => f n (regular_inclusion hl h hn)

#print axioms Agrees.transfer_cost
#print axioms Agrees.transfer_sharp
#print axioms family_of_limits
end Helmholtz.Simple.Diff.Regularization
end
