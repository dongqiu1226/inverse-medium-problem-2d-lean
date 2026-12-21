import Helmholtz.P1S6Word

/-! Lemma 6.3, lines 2513–2555. Class C. Directional word calculus for the Weyl exponential. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem word_smooth {f : Phase E → F} (hf : ContDiff ℝ ∞ f) (l : List (Phase E)) :
    ContDiff ℝ ∞ (word l f) := by
  induction l with
  | nil => exact hf
  | cons v l ih =>
    exact (contDiff_infty_iff_fderiv.mp ih).2.clm_apply (contDiff_const (c:=v))

theorem word_sub {f g : Phase E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (l : List (Phase E)) : word l (f-g) = word l f - word l g := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have hf' := (contDiff_infty_iff_fderiv.mp (word_smooth hf l)).1
    have hg' := (contDiff_infty_iff_fderiv.mp (word_smooth hg l)).1
    funext x
    rw [word,ih]
    dsimp only
    rw [fderiv_sub (hf' x) (hg' x)]
    rfl

theorem word_comp {f : Phase E → F} (hf : ContDiff ℝ ∞ f)
    (L : Phase E →L[ℝ] Phase E) (l : List (Phase E)) :
    word l (f ∘ L) = word (l.map L) f ∘ L := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have hd := (contDiff_infty_iff_fderiv.mp (word_smooth hf (l.map L))).1
    funext x
    rw [word,ih]
    dsimp only
    rw [fderiv_comp x (hd (L x)) L.differentiableAt,L.hasFDerivAt.fderiv]
    rfl

theorem word_zero_entry (l : List (Phase E)) (f : Phase E → F) (h : (0:Phase E) ∈ l) :
    word l f = 0 := by
  induction l with
  | nil => simp at h
  | cons v l ih =>
    rcases List.mem_cons.mp h with he|he
    · subst v
      funext x
      simp [word]
    rw [word,ih he]
    funext x
    simp

theorem word_ignored {f : Phase E → F} (hf : ContDiff ℝ ∞ f)
    (L : Phase E →L[ℝ] Phase E) (he : f ∘ L = f)
    (l : List (Phase E)) {v : Phase E} (hv : v ∈ l) (hl : L v = 0) :
    word l f = 0 := by
  have hz : (0:Phase E) ∈ l.map L := List.mem_map.mpr ⟨v,hv,hl⟩
  calc
    word l f = word l (f ∘ L) := by rw [he]
    _ = 0 := by rw [word_comp hf,word_zero_entry _ f hz];rfl

#print axioms word_smooth
#print axioms word_sub
#print axioms word_comp
#print axioms word_zero_entry
#print axioms word_ignored
end Helmholtz.Instability.P1Flow

