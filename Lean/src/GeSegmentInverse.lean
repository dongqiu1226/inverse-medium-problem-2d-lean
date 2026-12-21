import GeVariationTrace

/-!
Appendix B.2, lines 2998–2999. Classification A/C.
The inverse of the second derivative with zero endpoint values is
bounded on the unit segment. This proof works component by component,
so the symmetric two-dimensional argument loses no powers of h.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def onInterval (f g : ℝ → ℝ) := ContinuousOn f seg ∧
  ∀ t ∈ interiorTime, HasDerivAt f (g t) t

variable {f g w : ℝ → ℝ} {a b M : ℝ}

theorem onInterval.difference (h : onInterval f g)
    (ha : a ∈ seg) (hb : b ∈ seg) (hab : a < b) :
    ∃ c ∈ interiorTime, f b - f a = g c * (b-a) := by
  have h₁ := Icc_subset_Icc ha.1 hb.2
  have h₂ := Ioo_subset_Ioo ha.1 hb.2
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f hab (h.1.mono h₁)
    (fun t ht ↦ (h.2 t (h₂ ht)).differentiableAt.differentiableWithinAt)
  rw [(h.2 c (h₂ hc)).deriv] at he
  exact ⟨c,h₂ hc,((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩

theorem onInterval.osc_forward (h : onInterval f g)
    (hg : ∀ s ∈ interiorTime, |g s| ≤ M)
    (ha : a ∈ seg) (hb : b ∈ seg) (hab : a < b) :
    |f b - f a| ≤ M := by
  obtain ⟨c,hc,hf⟩ := h.difference ha hb hab
  rw [hf,abs_mul,abs_of_pos (sub_pos.mpr hab)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [ha.1,hb.2] : b-a ≤ 1)).trans
    (hg c hc)

theorem onInterval.osc (h : onInterval f g)
    (hg : ∀ s ∈ interiorTime, |g s| ≤ M)
    (ha : a ∈ seg) (hb : b ∈ seg) : |f b - f a| ≤ M := by
  rcases lt_trichotomy a b with hab|hab|hab
  · exact h.osc_forward hg ha hb hab
  · have hm := hg (1/2) ⟨by norm_num,by norm_num⟩
    rw [hab,sub_self,abs_zero]
    exact (abs_nonneg _).trans hm
  · rw [abs_sub_comm]
    exact h.osc_forward hg hb ha hab

theorem two_ends (hf : onInterval f g) (hg : onInterval g w)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) (hw : ∀ s ∈ interiorTime, |w s| ≤ M) :
    ∀ t ∈ seg, |f t| ≤ M ∧ |g t| ≤ M := by
  have h₀' : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
  have h₁' : (1:ℝ) ∈ seg := ⟨zero_le_one,le_rfl⟩
  obtain ⟨c,hc,he⟩ := hf.difference h₀' h₁' zero_lt_one
  have hgc : g c = 0 := by simpa [h₀,h₁] using he.symm
  have hbound : ∀ t ∈ seg, |g t| ≤ M := by
    intro t ht
    simpa [hgc] using hg.osc hw (inside hc) ht
  intro t ht
  refine ⟨?_,hbound t ht⟩
  simpa [h₀] using hf.osc (fun s hs ↦ hbound s (inside hs)) h₀' ht

theorem evolves.segment {N n : ℕ} {u v : Multiplier} {s : ℝ}
    (he : evolves u v) (hu : RayC N u) (hn : n+1 ≤ N) (hs : s ∈ Window) :
    onInterval (momentAt u s n) (momentAt v s n) :=
  ⟨moment_continuous hu hs hn,fun _ ht ↦ he.rate hu hn ht hs⟩

#print axioms onInterval.difference
#print axioms onInterval.osc_forward
#print axioms onInterval.osc
#print axioms two_ends
#print axioms evolves.segment
end Helmholtz.Concentration.BTwo.Ge
end
