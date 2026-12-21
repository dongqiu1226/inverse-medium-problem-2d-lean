import GeArcOffBound

/-!
Lemma 5.6, lines 1773–1774. Classification C.
Both integrations are on the actual Icc interval. C¹ endpoint
vanishing is used for A, whereas only B itself must vanish.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {a b M N κ k : ℝ} {φ v u w z : Scalar} {f g h F G : ZAmp}

theorem second_decay (hab : a ≤ b) (κ : ℝ) (hp : First φ v a b)
    (hf : FirstZ f g a b) (hg : FirstZ g h a b) (hu : Twice u w z a b)
    (hi : ∀ t ∈ Icc a b, v t*u t = 1)
    (he : f a = 0 ∧ f b = 0) (he' : g a = 0 ∧ g b = 0)
    (hc : ∀ t ∈ Icc a b, ‖f t‖ ≤ M ∧ ‖g t‖ ≤ M ∧ ‖h t‖ ≤ M)
    (hd : ∀ t ∈ Icc a b, |u t| ≤ N ∧ |w t| ≤ N ∧ |z t| ≤ N) :
    |κ|^2*‖modulated κ a b φ f‖ ≤ (b-a)*(8*M*N^2) := by
  have he₁ : shift f g u w a = 0 ∧ shift f g u w b = 0 := by
    simp [shift,he.1,he.2,he'.1,he'.2]
  have hh (t : ℝ) (ht : t ∈ Icc a b) :
      ‖shift f g u w t‖ ≤ 4*M*N ∧ ‖shiftD f g h u w z t‖ ≤ 4*M*N := by
    obtain ⟨h₁,h₂,h₃⟩ := hc t ht
    obtain ⟨h₄,h₅,h₆⟩ := hd t ht
    constructor
    · have ht' := shift_norm h₁ h₂ h₄ h₅
      linarith only [ht',norm_nonneg (shift f g u w t)]
    · exact (norm_add_le _ _).trans
        ((add_le_add (shift_norm h₂ h₃ h₄ h₅)
          (shift_norm h₁ h₂ h₅ h₆)).trans_eq (by ring))
  have hq := first_decay hab κ hp (shifted hf hg hu) hu.1 hi he₁ hh
    (fun t ht ↦ ⟨(hd t ht).1,(hd t ht).2.1⟩)
  have he₂ : |κ| * ‖modulated κ a b φ f‖ = ‖modulated κ a b φ (shift f g u w)‖ := by
    rw [← norm_rate,← norm_mul,off_parts hab κ hp hf hu.1 hi he,norm_neg]
  rw [sq,mul_assoc,he₂]
  exact hq.trans_eq (by ring)

def offCost (a b M N : ℝ) := (b-a)*(8*M*N^2 + 2*M*N)

theorem off_decay (hab : a ≤ b) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hk : 0 < k) (hκ : 0 < |κ|) (hp : First φ v a b)
    (hf : FirstZ f g a b) (hg : FirstZ g h a b) (hu : Twice u w z a b)
    (hi : ∀ t ∈ Icc a b, v t*u t = 1)
    (he : f a = 0 ∧ f b = 0) (he' : g a = 0 ∧ g b = 0)
    (hc : ∀ t ∈ Icc a b, ‖f t‖ ≤ M ∧ ‖g t‖ ≤ M ∧ ‖h t‖ ≤ M)
    (hd : ∀ t ∈ Icc a b, |u t| ≤ N ∧ |w t| ≤ N ∧ |z t| ≤ N)
    (hF : FirstZ F G a b) (hG : F a = 0 ∧ F b = 0)
    (hj : ∀ t ∈ Icc a b, ‖F t‖ ≤ M ∧ ‖G t‖ ≤ M) :
    ‖modulated κ a b φ f + modulated κ a b φ F/(k:ℂ)‖ ≤
      offCost a b M N * (1/|κ|^2 + 1/(k*|κ|)) := by
  have h₁ := second_decay hab κ hp hf hg hu hi he he' hc hd
  have h₂ := first_decay hab κ hp hF hu.1 hi hG hj
    (fun t ht ↦ ⟨(hd t ht).1,(hd t ht).2.1⟩)
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,
    mul_add (offCost a b M N),mul_one_div,mul_one_div]
  apply add_le_add
  · rw [le_div_iff₀ (by positivity),mul_comm]
    exact h₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by positivity)) (sub_nonneg.mpr hab))
  · rw [div_le_div_iff₀ hk (by positivity)]
    have ht := h₂.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity : 0 ≤ 8*M*N^2)) (sub_nonneg.mpr hab))
    unfold offCost
    linarith only [mul_le_mul_of_nonneg_right ht hk.le]

#print axioms second_decay
#print axioms off_decay
end Helmholtz.Simple.FiniteMorse.RealArc
end
