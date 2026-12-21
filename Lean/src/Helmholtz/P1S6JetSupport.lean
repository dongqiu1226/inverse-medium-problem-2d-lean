import Helmholtz.P1S6Perturbed

/-! Lemma 6.3, lines 2513–2555. Class C. Fixed supports of all differentiated symbols, including the endpoints of the b interval. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter
open scoped Topology

def incoming (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Set (Phase E) :=
  {x | 2 ≤ ‖pos x‖ ∧ ‖pos x‖ ≤ 3 ∧ inner ℝ (pos x) (mom x) ≤ -(1/20) ∧
        1/2 ≤ ‖mom x‖ ∧ ‖mom x‖ ≤ 2}

def box (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Set (Phase E) :=
  {x | ‖pos x‖ ≤ 3 ∧ ‖mom x‖ ≤ 2}

omit [FiniteDimensional ℝ E] in
theorem closed_incoming : IsClosed (incoming E) := by
  have hp := (pos (E:=E)).continuous
  have hm := (mom (E:=E)).continuous
  exact (isClosed_le continuous_const hp.norm).inter
    ((isClosed_le hp.norm continuous_const).inter
      ((isClosed_le (hp.inner (𝕜:=ℝ) hm) continuous_const).inter
        ((isClosed_le continuous_const hm.norm).inter (isClosed_le hm.norm continuous_const))))

omit [FiniteDimensional ℝ E] in
theorem closed_box : IsClosed (box E) :=
  (isClosed_le (pos (E:=E)).continuous.norm continuous_const).inter
    (isClosed_le (mom (E:=E)).continuous.norm continuous_const)

theorem all_jets (bg : M.Background) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℝ, A ≤ N →
      ∀ (s : Set (Phase E)), IsClosed s → ∀ a : Phase E → ℝ,
      (∀ b : ℝ, M.Admissible N b → ∀ x : E × E, a (pin b x) ≠ 0 → pin b x ∈ s) →
      ∀ x : Phase E, |par x| ≤ (N^3)⁻¹ → ∀ j : ℕ, iteratedFDeriv ℝ j a x ≠ 0 → x ∈ s := by
  obtain ⟨A,hA,h⟩ := M.admissible bg
  refine ⟨A,hA,fun N hn s hs a ha x hx j hj => ?_⟩
  have hp := inv_pos.mpr (pow_pos (zero_lt_one.trans_le (hA.trans hn)) 3)
  have he : |par x| < 2*(N^3)⁻¹ := by linarith
  by_contra hbad
  have hz : a =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hs.isOpen_compl.mem_nhds hbad,
      (par (E:=E)).continuous.abs.continuousAt.eventually (gt_mem_nhds he)] with y hy hy'
    by_contra he'
    exact hy (ha (par y) (h N hn _ (le_of_lt hy')) (project y) he')
  apply hj
  rw [(hz.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  cases j with
  | zero =>
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_zero,norm_zero]
  | succ j => rw [iteratedFDeriv_succ_const,Pi.zero_apply]

theorem fixed_support (bg : M.Background) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℝ, A ≤ N →
      ∀ (e : Fin 2 → E) (m : ℕ) (x : Phase E), |par x| ≤ (N^3)⁻¹ → ∀ j : ℕ,
      (iteratedFDeriv ℝ j (M.T lee e m N) x ≠ 0 → x ∈ box E) ∧
      (iteratedFDeriv ℝ j (M.R lee e m N) x ≠ 0 → x ∈ incoming E) := by
  obtain ⟨A,hA,h⟩ := M.all_jets bg
  refine ⟨A,hA,fun N hn e m x hx j => ⟨?_,?_⟩⟩
  · exact h N hn _ closed_box _ (fun b adm y => M.T_support lee e adm m (x:=y)) x hx j
  · refine h N hn _ closed_incoming _ ?_ x hx j
    intro b adm y hy
    obtain ⟨a,c,d,f,g⟩ := M.R_support lee e adm m hy
    exact ⟨a,c,d.le,f,g⟩

#print axioms incoming
#print axioms box
#print axioms closed_incoming
#print axioms closed_box
#print axioms all_jets
#print axioms fixed_support
end Model
end Helmholtz.Instability.P1Flow

