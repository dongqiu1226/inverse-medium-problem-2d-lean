import InxStripCone

/-!
TeX 2203–2207 and 2221–2230. Derive a global bound on changes in
horizontal momentum from the diameter of the active time interval,
without assuming that every ray is monotone. Then prove monotonicity
only for rays with the required high horizontal momentum.
-/
noncomputable section
open Set

namespace Helmholtz.Instability.Strip

theorem increasing {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨d,he,_⟩ := hd x hx
      exact he.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨d,he,h⟩ := hd x hx
      rw [he.deriv]
      exact h
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem derivative_lower {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ C ≤ d) :
    C*(b-a) ≤ f b-f a := by
  have hh : ContinuousOn (fun x ↦ f x-C*x) (Icc a b) :=
    hc.sub (continuousOn_const.mul continuousOn_id)
  have he := increasing hab hh (by
    intro x hx
    obtain ⟨d,he,h⟩ := hd x hx
    exact ⟨d-C*1,he.sub ((hasDerivAt_id' _).const_mul C),by linarith⟩)
  change f a - C*a ≤ f b - C*b at he
  linarith

theorem slope_bound {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ |d| ≤ C) :
    |f b-f a| ≤ C*(b-a) := by
  have hlo := derivative_lower (C := -C) hab hc (by
    intro x hx
    obtain ⟨d,he,h⟩ := hd x hx
    exact ⟨d,he,(abs_le.mp h).1⟩)
  have hhi := derivative_lower (C := -C) hab hc.neg (by
    intro x hx
    obtain ⟨d,he,h⟩ := hd x hx
    exact ⟨-d,he.neg,neg_le_neg (abs_le.mp h).2⟩)
  simp only [Pi.neg_apply] at hhi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem constant_segment {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    f b=f a := by
  have he := slope_bound (C := 0) hab hc (fun x hx ↦ ⟨0,hd x hx,abs_zero.le⟩)
  rw [zero_mul] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

/-- The first two constants are deliberately numerical. The dyadic
background can later be made as small as needed in C¹. -/
theorem variation {A F : ℝ → ℝ} (hd : ∀ t, HasDerivAt A (F t) t)
    (hb : ∀ t, |F t| ≤ 1/32)
    (he : ∀ s t, F s ≠ 0 → F t ≠ 0 → |t-s| ≤ 4) (t s : ℝ) :
    |A t-A s| ≤ 1/4 := by
  have hc : Continuous A := continuous_iff_continuousAt.mpr
    (fun x ↦ (hd x).continuousAt)
  have localBound (a b : ℝ) (h : a ≤ b) (hl : b-a ≤ 4) : |A b-A a| ≤ 1/8 :=
    (slope_bound h hc.continuousOn (fun x _ ↦ ⟨F x,hd x,hb x⟩)).trans (by linarith)
  have constant (a b : ℝ) (h : a ≤ b) (hz : ∀ x ∈ Ioo a b, F x=0) : A b=A a :=
    constant_segment h hc.continuousOn (fun x hx ↦ by rw [← hz x hx]; exact hd x)
  by_cases h : ∃ x, F x ≠ 0
  · obtain ⟨r,hr⟩ := h
    have near (a : ℝ) : |A a-A r| ≤ 1/8 := by
      rcases le_total (r+4) a with ha|ha
      · have h₀ := constant (r+4) a ha (by
          intro x hx
          by_contra hne
          linarith [hx.1,(abs_le.mp (he r x hr hne)).2])
        rw [h₀]
        exact localBound _ _ (by linarith) (by linarith)
      rcases le_total a (r-4) with hl|hl
      · have h₀ := constant a (r-4) hl (by
          intro x hx
          by_contra hne
          linarith [hx.2,(abs_le.mp (he r x hr hne)).1])
        rw [← h₀,abs_sub_comm]
        exact localBound _ _ (by linarith) (by linarith)
      rcases le_total a r with hu|hu
      · rw [abs_sub_comm]
        exact localBound _ _ hu (by linarith)
      · exact localBound _ _ hu (by linarith)
    have h₀ := abs_sub_le (A t) (A r) (A s)
    rw [abs_sub_comm (A r) (A s)] at h₀
    linarith [near t,near s]
  · push Not at h
    have h₀ : A t=A s := by
      rcases le_total s t with hh|hh
      · exact constant _ _ hh (fun x _ ↦ h x)
      · exact (constant _ _ hh (fun x _ ↦ h x)).symm
    rw [h₀,sub_self,abs_zero]
    norm_num

#print axioms increasing
#print axioms derivative_lower
#print axioms slope_bound
#print axioms constant_segment
#print axioms variation

end Helmholtz.Instability.Strip
end
