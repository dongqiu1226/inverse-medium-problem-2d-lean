import Helmholtz.P1S5OffDiagonal

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Dyadic interpolation on the whole plane. No classical derivatives
of the averaged normal tests are needed.
-/
noncomputable section
namespace Helmholtz.P1S5Window
open Helmholtz.Data Helmholtz.P1S5Kernel
set_option maxHeartbeats 1000000

def jump (f : Plane → ℝ) (j : Fin 2) (x : Plane) (t : ℝ) :=
  f (x+t • direction j)-f x

def Second (f : Plane → ℝ) (L : ℝ) : Prop :=
  ∀ (j : Fin 2) (x : Plane) (t : ℝ), 0 < t →
    |jump f j (x+t • direction j) t - jump f j x t| ≤ L*t^2

def Small (f : Plane → ℝ) (ε : ℝ) : Prop :=
  (∀ x, |f x| ≤ ε) ∧ ∀ j x t, 0 < t → |jump f j x t| ≤ ε*t

variable {f g : Plane → ℝ} {L M : ℝ}

theorem Second.sub (hf : Second f L) (hg : Second g M) : Second (f-g) (L+M) := by
  intro j x t ht
  have h := (abs_sub _ _).trans (add_le_add (hf j x t ht) (hg j x t ht))
  rw [add_mul]
  refine le_trans ?_ h
  apply le_of_eq
  congr 1
  simp only [jump,Pi.sub_apply]
  ring

theorem Second.double (hf : Second f L) (j : Fin 2) (x : Plane) {t : ℝ} (ht : 0 < t) :
    2*|jump f j x t| ≤ |jump f j x (2*t)| + L*t^2 := by
  rw [show 2*|jump f j x t| = |2*jump f j x t| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]]
  have he : 2*jump f j x t = jump f j x (2*t) -
      (jump f j (x+t • direction j) t - jump f j x t) := by
    simp only [jump,two_mul t,add_smul,← add_assoc x]
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add le_rfl (hf _ _ _ ht))

theorem interpolation {ε : ℝ} (hε : 0 < ε) (hL : 1 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f, Second f L → (∀ x, |f x| ≤ δ) → Small f ε := by
  obtain ⟨r,hr,hr'⟩ : ∃ r : ℝ, 0 < r ∧ 4*L*r = ε :=
    ⟨ε/(4*L),div_pos hε (by linarith),
      mul_div_cancel₀ _ (by linarith)⟩
  refine ⟨min ε (ε*r/4),lt_min hε (by positivity),?_⟩
  intro f hf h
  refine ⟨fun x => (h x).trans (min_le_left _ _),?_⟩
  intro j x t ht
  have hb (u : ℝ) (hu : r ≤ u) : |jump f j x u| ≤ ε*u/2 := by
    have ha := (abs_sub _ _).trans (add_le_add (h (x+u • direction j)) (h x))
    exact ha.trans (by nlinarith [min_le_right ε (ε*r/4)])
  rcases le_or_gt r t with h'|h'
  · exact (hb _ h').trans (by nlinarith)
  have hi (n : ℕ) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 2*r) (h₀ : r ≤ 2^n*u) :
      |jump f j x u| ≤ (ε-L*u)*u := by
    induction n generalizing u with
    | zero =>
      rw [pow_zero,one_mul] at h₀
      exact (hb _ h₀).trans (by
        have h₁ : L*u ≤ ε/2 := by nlinarith
        nlinarith)
    | succ n ih =>
      by_cases h₁ : r ≤ u
      · exact (hb _ h₁).trans (by
          have h₂ : L*u ≤ ε/2 := by nlinarith
          nlinarith)
      rw [pow_succ,mul_assoc] at h₀
      have h₂ := ih (2*u) (by positivity) (by linarith) h₀
      linarith only [hf.double j x hu,h₂,mul_nonneg (by linarith : 0 ≤ L) (sq_nonneg u)]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r/t) (by norm_num : (1:ℝ) < 2)
  apply (hi n _ ht (by linarith) ((div_lt_iff₀ ht).mp hn).le).trans
  have h₁ : 0 < L := by linarith
  nlinarith [mul_nonneg h₁.le (sq_nonneg t)]

#print axioms Second.sub
#print axioms Second.double
#print axioms interpolation
end Helmholtz.P1S5Window
end
