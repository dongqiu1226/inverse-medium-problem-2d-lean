import SmoothPotentials

/-!
Lemma 2.1. Uniformity of every fixed derivative order over a finite
family of actual compactly supported functions. The test radius and
the family precede k. Constants at different orders need not coincide.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

variable {L : ℝ} {g : Fn}

theorem compact_of_exterior (h : ∀ x : Plane, L+2 ≤ ‖x‖ → g x = 0) :
    HasCompactSupport g := by
  have hs : Function.support g ⊆ Metric.closedBall (0:Plane) (L+2) := by
    intro x hx
    have he : ‖x‖ < L+2 := lt_of_not_ge (fun h' => hx (h x h'))
    simpa [Metric.mem_closedBall] using he.le
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport g)
    (closure_minimal hs Metric.isClosed_closedBall)

theorem global_bound {E : Type*} [NormedAddCommGroup E] {u : Plane → E}
    (hc : Continuous u) (hs : HasCompactSupport u) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖u x‖ ≤ M := by
  have hK : IsCompact (insert (0:Plane) (tsupport u)) :=
    (show IsCompact (tsupport u) from hs).insert _
  obtain ⟨x,_,hx⟩ := hK.exists_isMaxOn ⟨0,mem_insert _ _⟩ hc.norm.continuousOn
  refine ⟨‖u x‖+1,by positivity,?_⟩
  intro y
  by_cases he : u y = 0
  · rw [he,norm_zero]
    positivity
  · have hy : y ∈ tsupport u := subset_closure (show y ∈ Function.support u from he)
    exact (show ‖u y‖ ≤ ‖u x‖ from hx (mem_insert_of_mem _ hy)).trans
      (le_add_of_nonneg_right zero_le_one)

/-- This is the only bridge needed here from compact support to
bounds on the iterated Fréchet derivatives, including order zero. -/
theorem derivative_bound (hc : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ M := by
  have hu : Continuous (iteratedFDeriv ℝ k g) :=
    hc.continuous_iteratedFDeriv (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  have hk : HasCompactSupport (iteratedFDeriv ℝ k g) := by
    apply HasCompactSupport.iteratedFDeriv
    exact hs
  exact global_bound hu hk

theorem uniform_derivative_bound (K : Finset Fn)
    (hK : ∀ g ∈ K, ContDiff ℝ ∞ g ∧ HasCompactSupport g) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ g ∈ K, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ M := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert f K h ih =>
    obtain ⟨N,hN,hb⟩ := ih (fun g hg => hK g (Finset.mem_insert.mpr (Or.inr hg)))
    have hf := hK f (Finset.mem_insert_self _ _)
    obtain ⟨M,hM,hm⟩ := derivative_bound hf.1 hf.2 k
    refine ⟨max M N,hM.trans_le (le_max_left _ _),?_⟩
    intro g hg x
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact (hm x).trans (le_max_left _ _)
    · exact (hb g hg x).trans (le_max_right _ _)

theorem smooth_family {A : Set Fn} {C R ρ : ℝ}
    (ha : compactC1 A) (hne : A.Nonempty)
    (hm : ∀ m ∈ A, Coefficient m C) (hf : ∀ m ∈ A, flatOutside m R)
    (hl : ∀ m ∈ A, leaves m R) (hL : 0 ≤ L) (hLρ : L < ρ) (hr : R < ρ)
    (hi : LocalInverse) (hg : CircleExistence C ρ) :
    ∃ (d : ℝ) (K : Finset Fn), 0 < d ∧ K.Nonempty ∧
      (∀ g ∈ K, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        ∀ x : Plane, L+2 ≤ ‖x‖ → g x = 0) ∧
      (∀ k : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ g ∈ K, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ M) ∧
      ∀ m ∈ A, ∃ g ∈ K, ∀ x : Plane, ‖x‖ ≤ L → Positive m g d x := by
  obtain ⟨d,K,hd,hs,hu⟩ := uniform_smooth ha hne hm hf hl hL hLρ hr hi hg
  have h₀ (g) (h : g ∈ K) : ContDiff ℝ ∞ g ∧ HasCompactSupport g :=
    ⟨(hs g h).1,compact_of_exterior (hs g h).2⟩
  obtain ⟨n,hn⟩ := hne
  obtain ⟨f,hf',_⟩ := hu n hn
  exact ⟨d,K,hd,⟨f,hf'⟩,fun g h => ⟨(h₀ g h).1,(h₀ g h).2,(hs g h).2⟩,
    uniform_derivative_bound K h₀,hu⟩

#print axioms compact_of_exterior
#print axioms global_bound
#print axioms derivative_bound
#print axioms uniform_derivative_bound
#print axioms smooth_family

end Helmholtz.Concentration.Shortening.Rounding
end
