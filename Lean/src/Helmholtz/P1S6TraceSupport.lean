import Helmholtz.P1S6Trace

/-! Lemma 6.3, lines 2513–2555. Class C. Every coefficient is supported on forward trajectories meeting the source disk, in the full momentum variables. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter
open scoped Topology
variable {N b : ℝ}

theorem initial_zero (adm : M.Admissible N b) {x : E × E}
    (hx : x ∉ M.traced lee N b) :
    M.initialSource N (pin b x) = 0 := by
  by_cases h : x ∈ M.Layer N b
  · have hq : 1/2 < ‖x.1‖ := by
      by_contra! he
      exact hx ⟨h,0,le_rfl,by simpa only [M.frozen_init] using he⟩
    exact mul_eq_zero_of_left (adm.support x.1 hq) _
  · have hp : 1/8 ≤ |M.p N (pin b x)| := le_of_not_ge h
    exact mul_eq_zero_of_right _ (cutoff_zero hp)

theorem amplitude_zero {s : ℝ → Phase E → ℝ}
    (hs : ∀ y ∉ M.traced lee N b, s N (pin b y) = 0)
    {x : E × E} (hx : x ∉ M.traced lee N b) :
    M.amplitude lee s N (pin b x) = 0 := by
  have he : EqOn (fun t => s N (M.Φ lee N t (pin b x))) (fun _ => 0) (uIcc (0:ℝ) 19) := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 19)] at ht
    exact hs _ (fun h => hx (M.trace_earlier lee ht.1 h))
  unfold amplitude carry timeIntegral
  simp only [Function.comp_apply]
  rw [intervalIntegral.integral_congr he]
  simp

variable (e : Fin 2 → E)

theorem source_zero (adm : M.Admissible N b) (m : ℕ) :
    ∀ x ∉ M.traced lee N b, M.source lee e m N (pin b x) = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hx
    cases m with
    | zero =>
      rw [source]
      exact M.initial_zero lee adm hx
    | succ n =>
      rw [source]
      apply neg_eq_zero.mpr
      apply Finset.sum_eq_zero
      intro j _
      apply M.local_D
      filter_upwards [(M.closed_traced lee adm).isOpen_compl.mem_nhds hx] with y hy
      exact M.amplitude_zero lee (ih j.val j.isLt) hy

theorem coefficient_zero (adm : M.Admissible N b) (m : ℕ)
    {x : E × E} (hx : x ∉ M.traced lee N b) :
    M.coefficient lee e m N (pin b x) = 0 :=
  M.amplitude_zero lee (M.source_zero lee e adm m) hx

theorem coefficient_incoming (adm : M.Admissible N b) (m : ℕ) {x : E × E}
    (lo : 2 ≤ ‖x.1‖) (hi : ‖x.1‖ ≤ 3)
    (h : M.coefficient lee e m N (pin b x) ≠ 0) :
    inner ℝ x.1 x.2 < -(1/20) ∧ 1/2 ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 2 := by
  apply M.inward lee adm _ lo (by linarith)
  by_contra he
  exact h (M.coefficient_zero lee e adm m he)

#print axioms initial_zero
#print axioms amplitude_zero
#print axioms source_zero
#print axioms coefficient_zero
#print axioms coefficient_incoming
end Model
end Helmholtz.Instability.P1Flow

