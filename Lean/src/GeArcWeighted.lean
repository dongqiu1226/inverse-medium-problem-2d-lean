import GeArcDistortion

/-!
Lemma 5.6, lines 1770 and 1785–1791. Classification C.
C² and the weighted third derivative suffice. The mean-value bound
applies also at the center without canceling the displacement.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def TraceBound (R M : ℝ) (F : Trace) :=
  ∀ t ∈ zone R, InBox (F t).v (F t).d (F t).dd M

def Weighted (R M ρ : ℝ) (F : Trace) :=
  TraceBound R M F ∧ ∀ t ∈ zone R,
    ∃ u : ℝ, HasDerivAt (fun y ↦ (F y).dd) u t ∧ ρ*|u| ≤ M

variable {R M ρ x y d : ℝ} {F : Trace} {f : Scalar}

theorem uniform_slope (hx : x ∈ zone R) (hy : y ∈ zone R)
    (h : ∀ t ∈ zone R, ∃ u : ℝ, HasDerivAt f u t ∧ |u| ≤ M) :
    |f x-f y| ≤ M*|x-y| := by
  have hh (t : ℝ) (ht : t ∈ zone R) (u : ℝ) (hu : u ∈ zone R) (hs : t < u) :
      |f u-f t| ≤ M*|u-t| := by
    have hb : Icc t u ⊆ zone R := fun _ hv ↦ ⟨ht.1.trans_le hv.1,hv.2.trans_lt hu.2⟩
    have hd (v : ℝ) (hv : v ∈ Icc t u) : DifferentiableAt ℝ f v := by
      obtain ⟨_,h₁,_⟩ := h v (hb hv)
      exact h₁.differentiableAt
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f hs
      (fun v hv ↦ (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv ↦ (hd v (Ioo_subset_Icc_self hv)).differentiableWithinAt)
    obtain ⟨g,hg,hg'⟩ := h z (hb (Ioo_subset_Icc_self hz))
    rw [hg.deriv] at he
    rw [← (eq_div_iff (sub_ne_zero.mpr hs.ne')).mp he,abs_mul]
    exact mul_le_mul_of_nonneg_right hg' (abs_nonneg _)
  rcases lt_trichotomy x y with ht|ht|ht
  · rw [abs_sub_comm (f x),abs_sub_comm x]
    exact hh _ hx _ hy ht
  · simp [ht]
  · exact hh _ hy _ hx ht

theorem Weighted.match_samples (hf : Weighted R M ρ F) (hw : Whole R F)
    (hr : 0 < ρ) (hx : x ∈ zone R) (hy : y ∈ zone R)
    (hd : |x-y| ≤ d) (hr' : |x-y|/ρ ≤ d) :
    Match True (Sample.uniform M) d (F x) (F y) := by
  have h₁ := hf.1 x hx
  have h₂ := hf.1 y hy
  have hm := (abs_nonneg _).trans h₁.1
  refine ⟨⟨h₁.1,h₂.1,?_⟩,⟨h₁.2.1,h₂.2.1,?_⟩,fun _ ↦ ⟨h₁.2.2,h₂.2.2,?_⟩⟩
  · exact (uniform_slope hx hy (f := fun t ↦ (F t).v) (M := M)
      (fun t ht ↦ ⟨_,(hw t ht).1,(hf.1 t ht).2.1⟩)).trans
      (mul_le_mul_of_nonneg_left hd hm)
  · exact (uniform_slope hx hy (f := fun t ↦ (F t).d) (M := M)
      (fun t ht ↦ ⟨_,(hw t ht).2.1,(hf.1 t ht).2.2⟩)).trans
      (mul_le_mul_of_nonneg_left hd hm)
  have hu (t : ℝ) (ht : t ∈ zone R) :
      ∃ u, HasDerivAt (fun y ↦ (F y).dd) u t ∧ |u| ≤ M/ρ := by
    obtain ⟨u,h₃,h₄⟩ := hf.2 t ht
    exact ⟨u,h₃,(le_div_iff₀ hr).mpr (by rwa [mul_comm])⟩
  exact (uniform_slope hx hy hu).trans
    ((le_of_eq (by ring : M/ρ*|x-y| = M*(|x-y|/ρ))).trans
      (mul_le_mul_of_nonneg_left hr' hm))

#print axioms uniform_slope
#print axioms Weighted.match_samples
end Helmholtz.Simple.FiniteMorse.RealArc
end
