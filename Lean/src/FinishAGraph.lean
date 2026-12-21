import FinishAEvalRiesz

/-! Independent elliptic input for the spatial-endpoint version of
Lemma 4.2 (main.tex 815–816, 895–897). The input is the ordinary
interior elliptic estimate and scalar Sobolev embedding on a ball.
It concerns a finite chain of graph elements at one parameter.
No evolution, spectral multiplier, inverse power, matrix element,
hypothesis on the rays, or estimate comparing different h occurs. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Op Smoothing)
open Helmholtz.P1S4Resolvent
set_option maxHeartbeats 2000000

def LocalSize (m : Plane → ℝ) (h : ℝ) (x : Plane) (r : ℕ) (B : ℝ) :=
  ∀ i : ℕ, 1 ≤ i → i ≤ r → ∀ y ∈ closedBall x 1,
    h^i * ‖iteratedFDeriv ℝ i m y‖ ≤ B

def BallEstimate (j p r : ℕ) (c C B D : ℝ) :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ m : Plane → ℝ, ContDiff ℝ ∞ m →
    (∀ x, c ≤ m x ∧ m x ≤ C) → ∀ x, LocalSize m h x r B →
    ∀ u : ℕ → State, (∀ i < p, Graph m h (u i) (u (i+1))) →
    ∀ L : ℝ, 0 ≤ L → (∀ i ≤ p, ‖u i‖ ≤ L) →
    ∃ v : Plane → ℂ, ⇑(u 0) =ᵐ[volume] v ∧ ContDiff ℝ j v ∧
      ∀ i ≤ j, ‖iteratedFDeriv ℝ i v x‖ ≤ D*(h^(i+1))⁻¹*L

/-- At derivative order j choose a graph order p with 2p > j+1
and finitely many coefficient derivatives. The supplied constant
depends on ellipticity and those local scaled bounds only. -/
def Interior :=
  ∀ j : ℕ, ∃ p r : ℕ, ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B →
    ∃ D : ℝ, 0 < D ∧ BallEstimate j p r c C B D

variable {m : Plane → ℝ} {J : Op} {h c C D : ℝ}

def chain (J : Op) (p : ℕ) (f : State) (i : ℕ) : State :=
  (J^(p-i)) (((1-J)^i) f)

theorem first_term (p : ℕ) (f : State) : chain J p f 0 = (J^p) f := by
  rw [chain,Nat.sub_zero,pow_zero]
  rfl

theorem chain_graph (hJ : IsResolvent m h J) (p : ℕ) (f : State) :
    ∀ i < p, Graph m h (chain J p f i) (chain J p f (i+1)) := by
  intro i hi
  let v := ((1-J)^i) f
  let t := p-(i+1)
  have hp : p-i = t+1 := by unfold t; omega
  have ha : chain J p f i = J ((J^t) v) := by
    rw [chain,hp,pow_succ' J]
    rfl
  have hb : chain J p f (i+1) = (J^t) v - chain J p f i := by
    have he : ((1-J)^(i+1)) f = v-J v := by
      rw [pow_succ']
      rfl
    rw [chain,he,map_sub,chain,hp,pow_succ J]
    rfl
  rw [hb]
  exact (hJ _ _).mpr ha.symm

theorem chain_size (hj : ‖J‖ ≤ D) (p : ℕ) (f : State) :
    ∀ i ≤ p, ‖chain J p f i‖ ≤ (1+D)^p*‖f‖ := by
  have hd := (norm_nonneg _).trans hj
  have hb (A : Op) (ha : ∀ u : State, ‖A u‖ ≤ (1+D)*‖u‖) (j : ℕ) (u : State) :
      ‖(A^j) u‖ ≤ (1+D)^j*‖u‖ := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_mul] <;> exact le_rfl
    | succ j ih =>
      rw [pow_succ' A,pow_succ' (1+D),mul_assoc]
      exact (ha ((A^j) u)).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  have hl (u : State) := (J.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hj (norm_nonneg u))
  have h₁ (u : State) : ‖J u‖ ≤ (1+D)*‖u‖ :=
    (hl u).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg u))
  have h₂ (u : State) : ‖((1:Op)-J) u‖ ≤ (1+D)*‖u‖ := by
    change ‖u-J u‖ ≤ _
    rw [add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hl u))
  intro i hi
  refine ((hb J h₁ (p-i) (((1-J)^i) f)).trans
    (mul_le_mul_of_nonneg_left (hb _ h₂ i f) (by positivity))).trans_eq ?_
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hi]

theorem local_size (hm : ContDiff ℝ ∞ m) (h : ℝ) (x : Plane) (r : ℕ) :
    ∃ B > (0:ℝ), ∀ z ∈ closedBall x 1, LocalSize m h z r B := by
  induction r with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro z hz i hi hi'
    omega
  | succ r ih =>
    obtain ⟨B,hB,h₁⟩ := ih
    have hc : Continuous (fun y => h^(r+1) * ‖iteratedFDeriv ℝ (r+1) m y‖) :=
      continuous_const.mul ((hm.continuous_iteratedFDeriv (by
        exact_mod_cast (le_top : ((r+1:ℕ):ℕ∞) ≤ ⊤))).norm)
    obtain ⟨D,hD⟩ := (isCompact_closedBall x 2).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max B D,hB.trans_le (le_max_left _ _),?_⟩
    intro z hz i hi hi' y hy
    rcases hi'.eq_or_lt with rfl|hi'
    · have hv : y ∈ closedBall x 2 := mem_closedBall.mpr ((dist_triangle y z x).trans
        (by linarith [mem_closedBall.mp hy,mem_closedBall.mp hz]))
      exact (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]
        exact (hD _ hv).trans (le_max_right _ _))
    exact (h₁ z hz i hi (Nat.le_of_lt_succ hi') y hy).trans (le_max_left _ _)

#print axioms chain_graph
#print axioms chain_size
end Helmholtz.Main.Evaluation
end
