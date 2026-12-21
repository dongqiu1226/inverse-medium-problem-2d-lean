import Helmholtz.P1S6EllipticHierarchy

/-! Lemma 6.3, lines 2513–2555. Class C. Every elliptic coefficient vanishes on the same open neighborhood of the characteristic set. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter
open scoped Topology

omit [FiniteDimensional ℝ E] in
theorem word_zero {x : Phase E} {a : Phase E → ℝ} (ha : ∀ᶠ y in 𝓝 x, a y = 0)
    (l : List (Phase E)) : word l a x = 0 := by
  induction l generalizing x with
  | nil => exact ha.self_of_nhds
  | cons v l ih =>
    have he : word l a =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [eventually_eventually_nhds.mpr ha] with y hy
      exact ih hy
    rw [word]
    dsimp only
    rw [((hasFDerivAt_const 0 x).congr_of_eventuallyEq he).fderiv]
    rfl

variable (e : Fin 2 → E) {N : ℝ}

omit [FiniteDimensional ℝ E] in
theorem cp_zero {x : Phase E} {a : Phase E → ℝ} (ha : ∀ᶠ y in 𝓝 x, a y = 0)
    (j : ℕ) : M.cp e j N a x = 0 := by
  have hh (v : Fin j → Fin 2) : M.cpTerm e j v N a x = 0 := by
    unfold cpTerm contraction
    rw [word_zero ha _,word_zero ha _]
    ring
  simp [cp,hh]

omit [FiniteDimensional ℝ E] in
theorem elliptic_zero (m : ℕ) (x : Phase E) (h : ∀ᶠ y in 𝓝 x, M.offShell N y = 0) :
    M.ellipticSource e m N x = 0 := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    cases m with
    | zero =>
      rw [ellipticSource]
      exact h.self_of_nhds
    | succ n =>
      rw [ellipticSource]
      apply neg_eq_zero.mpr
      apply Finset.sum_eq_zero
      intro j _
      apply M.cp_zero
      filter_upwards [eventually_eventually_nhds.mpr h] with y hy
      unfold quotient
      rw [ih j.val j.isLt y hy,mul_zero]

omit [FiniteDimensional ℝ E] in
theorem away (hn : 1 ≤ N) (m : ℕ) {x : Phase E} (hp : |M.p N x| < 1/16) :
    M.ellipticSource e m N x = 0 := by
  apply M.elliptic_zero
  filter_upwards [(M.p_smooth hn).continuous.abs.continuousAt.eventually
    (gt_mem_nhds hp)] with y hy
  unfold offShell initialSource shell
  rw [Function.comp_apply,cutoff_one (le_of_lt hy),mul_one,sub_self]

omit [FiniteDimensional ℝ E] in
theorem elliptic_identity (hn : 1 ≤ N) (m : ℕ) (x : Phase E) :
    M.p N x * M.C e m N x = M.ellipticSource e m N x := by
  unfold C quotient inverseSymbol
  rcases lt_or_ge |M.p N x| (1/16) with hp|hp
  · rw [M.away e hn m hp,mul_zero,mul_zero]
  have h : M.p N x ≠ 0 := abs_pos.mp (by linarith)
  rw [Function.comp_apply,divide_far hp,← mul_assoc,mul_inv_cancel₀ h,one_mul]

#print axioms word_zero
#print axioms cp_zero
#print axioms elliptic_zero
#print axioms away
#print axioms elliptic_identity
end Model
end Helmholtz.Instability.P1Flow

