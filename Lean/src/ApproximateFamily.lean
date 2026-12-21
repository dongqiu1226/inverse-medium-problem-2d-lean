import AmbientCurvature

/-!
Appendix A. The approximating family for one fixed rough coefficient
can be only a convergent sequence together with its limit. No extra
compactness hypothesis about all smooth approximations is necessary.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

def sequenceFamily (m : Fn) (a : ℕ → Fn) := insert m (Set.range a)

theorem close_self (m : Fn) {ε : ℝ} (he : 0 < ε) : C1Close m m ε := by
  intro x
  simpa only [sub_self,abs_zero,norm_zero] using And.intro he.le he.le

theorem close_swap {m n : Fn} {ε d : ℝ} (h : C1Close m n ε) (he : ε ≤ d) :
    C1Close n m d := by
  intro x
  rw [abs_sub_comm,norm_sub_rev]
  exact ⟨(h x).1.trans he,(h x).2.trans he⟩

theorem constant_subsequence {g : ℕ → Fn} {n : Fn}
    (h : ∀ i : ℕ, ∃ j ≥ i, g j = n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, g (σ i) = n := by
  choose y hy he using h
  let σ : ℕ → ℕ := Nat.rec (y 0) (fun _ j => y (j+1))
  refine ⟨σ,strictMono_nat_of_lt_succ ?_,?_⟩
  · intro i
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hy (σ i + 1))
  · intro i
    cases i with
    | zero => exact he 0
    | succ j => exact he (σ j + 1)

theorem sequence_compact {m : Fn} {a : ℕ → Fn} (h : convergesC1 a m) :
    compactC1 (sequenceFamily m a) := by
  intro g hg
  by_cases hex : ∃ n : Fn, ∀ i : ℕ, ∃ j ≥ i, g j = n
  · obtain ⟨n,hn⟩ := hex
    obtain ⟨σ,hσ,he⟩ := constant_subsequence hn
    have hm : n ∈ sequenceFamily m a := (he 0) ▸ hg (σ 0)
    refine ⟨n,hm,σ,hσ,?_⟩
    intro ε hε
    exact Eventually.of_forall fun i => by dsimp only; rw [he i]; exact close_self n hε
  push_neg at hex
  have hf (n : Fn) : ∀ᶠ i in atTop, g i ≠ n := by
    obtain ⟨j,hj⟩ := hex n
    exact eventually_atTop.2 ⟨j,hj⟩
  have front (N : ℕ) : ∀ᶠ i in atTop, ∀ j < N, g i ≠ a j := by
    induction N with
    | zero => exact Eventually.of_forall (fun i j hj => (Nat.not_lt_zero _ hj).elim)
    | succ n ih =>
      filter_upwards [ih,hf (a n)] with i hi hn
      intro j hj
      rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h' | h'
      · exact hi j h'
      · rwa [h']
  refine ⟨m,mem_insert _ _,id,strictMono_id,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h ε hε)
  filter_upwards [front N,hf m] with i hi hm
  rcases (show g i = m ∨ g i ∈ Set.range a from hg i) with he | ⟨j,hj⟩
  · exact (hm he).elim
  · have hs : N ≤ j := le_of_not_gt (fun h' => hi j h' hj.symm)
    change C1Close (g i) m ε
    rw [← hj]
    exact hN j hs

def accuracy (j : ℕ) := ((j:ℝ)+1)⁻¹

theorem accuracy_pos (j : ℕ) : 0 < accuracy j := by unfold accuracy; positivity

theorem accuracy_zero : Tendsto accuracy atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp ht

theorem approximation_compact {m : Fn} {a : ℕ → Fn}
    (h : ∀ j, C1Close m (a j) (accuracy j)) :
    compactC1 (sequenceFamily m a) := by
  apply sequence_compact
  intro ε hε
  filter_upwards [accuracy_zero.eventually (Iio_mem_nhds hε)] with j hj
  exact close_swap (h j) (le_of_lt hj)

#print axioms close_self
#print axioms close_swap
#print axioms constant_subsequence
#print axioms sequence_compact
#print axioms accuracy_pos
#print axioms accuracy_zero
#print axioms approximation_compact

end Helmholtz.Concentration.Shortening.Rounding
end
