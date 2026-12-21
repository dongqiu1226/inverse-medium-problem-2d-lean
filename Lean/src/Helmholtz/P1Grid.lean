import Helmholtz.P1Mesh

/-! Lemma 4.2, lines 883–891. C. A chord bound for actual discrete
sequences, including either orientation. Norm continuity, not a
Lipschitz assumption on Y, suffices. -/
noncomputable section
open Helmholtz.P1Path Set
namespace Helmholtz.P1Grid

def tick (L i : ℕ) : ℝ := (i:ℝ) / L

theorem tick_mono (L : ℕ) : Monotone (tick L) := by
  intro i j h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem unit_tick (L i : ℕ) : tick L (i+1) - tick L i = 1/(L:ℝ) := by
  unfold tick
  push_cast
  ring

/-- Accumulate a uniform one-step bound on an arbitrary subinterval. -/
theorem chord_forward {L : ℕ} (u : ℕ → Phase) {i j : ℕ} (hij : i ≤ j)
    (w : Phase) (A : ℝ)
    (h : ∀ k, i ≤ k → k < j →
      ‖u (k+1) - u k - (1/(L:ℝ)) • w‖ ≤ A * (1/(L:ℝ))) :
    ‖u j - u i - (tick L j - tick L i) • w‖ ≤ A * (tick L j - tick L i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have he : u (k+1) - u i - (tick L (k+1) - tick L i) • w =
        (u (k+1) - u k - (1/(L:ℝ)) • w) + (u k - u i - (tick L k - tick L i) • w) := by
      rw [← unit_tick L k,sub_smul,sub_smul,sub_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (h k hik (Nat.lt_succ_self _))
      (ih (fun i hi hlt => h i hi (Nat.lt_succ_of_lt hlt)))).trans_eq ?_)
    rw [← unit_tick L k]
    ring

theorem chord {L : ℕ} (u : ℕ → Phase) (i j : ℕ) (w : Phase) (A : ℝ)
    (h : ∀ k, min i j ≤ k → k < max i j →
      ‖u (k+1) - u k - (1/(L:ℝ)) • w‖ ≤ A * (1/(L:ℝ))) :
    ‖u j - u i - (tick L j - tick L i) • w‖ ≤ A * |tick L j - tick L i| := by
  rcases le_total i j with hle | hle
  · rw [min_eq_left hle,max_eq_right hle] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (tick_mono L hle))]
    exact chord_forward u hle w A h
  · rw [min_eq_right hle,max_eq_left hle] at h
    have he : u j - u i - (tick L j - tick L i) • w =
        -(u i - u j - (tick L i - tick L j) • w) := by
      rw [sub_smul, sub_smul]
      abel
    rw [he,norm_neg,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (tick_mono L hle))]
    exact chord_forward u hle w A h

theorem speed {L : ℕ} (u : ℕ → Phase) {V : ℝ}
    (hs : ∀ k < L, ‖u (k+1) - u k‖ ≤ V * (1/(L:ℝ)))
    {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) :
    ‖u j - u i‖ ≤ V * |tick L j - tick L i| := by
  simpa only [smul_zero,sub_zero] using
    chord (L:=L) u i j 0 V (fun k _ hk => by
      simpa using hs k (lt_of_lt_of_le hk (max_le hi hj)))

theorem local_error {L : ℕ} (u : ℕ → Phase) (Y : Phase → Phase)
    {V t η : ℝ} {ω : ℝ → ℝ} (hw : Monotone ω)
    (hc : ∀ i ≤ L, ∀ j ≤ L, ‖t • Y (u j) - t • Y (u i)‖ ≤ ω ‖u j-u i‖)
    (hs : ∀ k < L, ‖u (k+1) - u k‖ ≤ V * (1/(L:ℝ)))
    (he : ∀ k < L, ‖u (k+1) - u k - (1/(L:ℝ)) • (t • Y (u k))‖ ≤ η * (1/(L:ℝ)))
    {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) (hv : 0 ≤ V) :
    ‖u j - u i - (tick L j - tick L i) • (t • Y (u i))‖ ≤
      (η + ω (V * |tick L j - tick L i|)) * |tick L j - tick L i| := by
  apply chord
  intro k hlo hup
  have hk := lt_of_lt_of_le hup (max_le hi hj)
  have hmid : |tick L k - tick L i| ≤ |tick L j - tick L i| := by
    have h1 := tick_mono L hlo
    have h2 := tick_mono L hup.le
    rcases le_total i j with hle | hle
    · rw [min_eq_left hle] at h1
      rw [max_eq_right hle] at h2
      rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
      linarith
    · rw [min_eq_right hle] at h1
      rw [max_eq_left hle] at h2
      rw [abs_of_nonpos (sub_nonpos.mpr h2),abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
      linarith
  have hclose := (hc i hi k hk.le).trans (hw ((speed u hs hi hk.le).trans
    (mul_le_mul_of_nonneg_left hmid hv)))
  have hident : u (k+1) - u k - (1/(L:ℝ)) • (t • Y (u i)) =
      (u (k+1) - u k - (1/(L:ℝ)) • (t • Y (u k))) +
        (1/(L:ℝ)) • (t • Y (u k) - t • Y (u i)) := by
    rw [smul_sub]
    abel
  rw [hident,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (he k hk) ?_)
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right hclose (by positivity)

#print axioms tick_mono
#print axioms unit_tick
#print axioms chord_forward
#print axioms chord
#print axioms speed
#print axioms local_error
end Helmholtz.P1Grid
end

