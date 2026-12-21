import Helmholtz.P1S4Arc

/-! Lemma 4.4, C. Squeeze Hausdorff measure of the image and
the integral of the metric speed between common local bounds. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data
open scoped ENNReal
namespace Helmholtz.P1S4Arc

variable {f : ℝ → Plane} {v : ℝ → ℝ} {s : Set ℝ} {a b k : ℝ}

def speedMeasure (v : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (v x))

abbrev H : Measure Plane := Measure.hausdorffMeasure 1

theorem Stretch.upper (h : Stretch f v s a b) :
    H (f '' s) ≤ ENNReal.ofReal b * volume s := by
  have hl : LipschitzOnWith (Real.toNNReal b) f s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.coe_toNNReal _ (h.pos.le.trans h.order)]
    exact (h.chord _ hx _ hy).2
  have h' := hl.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real,ENNReal.rpow_one] at h'
  exact h'

theorem Stretch.lower (h : Stretch f v s a b) (hi : InjOn f s) :
    ENNReal.ofReal a * volume s ≤ H (f '' s) := by
  have hl : LipschitzOnWith (Real.toNNReal a⁻¹) (Function.invFunOn f s) (f '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hi.leftInvOn_invFunOn hx,hi.leftInvOn_invFunOn hy,
      Real.coe_toNNReal _ (inv_nonneg.mpr h.pos.le),le_inv_mul_iff₀ h.pos]
    exact (h.chord _ hx _ hy).1
  have h' := hl.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hi.invFunOn_image (Subset.refl _),hausdorffMeasure_real,ENNReal.rpow_one] at h'
  calc
    _ ≤ ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * H (f '' s)) := by
      exact mul_le_mul_right h' _
    _ = H (f '' s) := by
      rw [← mul_assoc,← ENNReal.ofReal_mul h.pos.le,mul_inv_cancel₀ h.pos.ne',
        ENNReal.ofReal_one,one_mul]

theorem Stretch.speed_bounds (h : Stretch f v s a b) (hs : MeasurableSet s) :
    ENNReal.ofReal a * volume s ≤ speedMeasure v s ∧
      speedMeasure v s ≤ ENNReal.ofReal b * volume s := by
  rw [speedMeasure,withDensity_apply _ hs,← setLIntegral_const,← setLIntegral_const]
  exact ⟨setLIntegral_mono' hs (fun x hx => ENNReal.ofReal_le_ofReal (h.speed x hx).1),
    setLIntegral_mono' hs (fun x hx => ENNReal.ofReal_le_ofReal (h.speed x hx).2)⟩

def Close (k : ℝ) (x y : ℝ≥0∞) : Prop :=
  x ≤ ENNReal.ofReal k * y ∧ y ≤ ENNReal.ofReal k * x

theorem Stretch.close (h : Stretch f v s a b) (hs : MeasurableSet s)
    (hi : InjOn f s) (hk : 1 < k) (hb : b ≤ k*a) :
    Close k (H (f '' s)) (speedMeasure v s) := by
  have h₀ : ENNReal.ofReal b * volume s ≤
      ENNReal.ofReal k * (ENNReal.ofReal a * volume s) := by
    rw [← mul_assoc,← ENNReal.ofReal_mul (zero_lt_one.trans hk).le]
    gcongr
  obtain ⟨h₁,h₂⟩ := h.speed_bounds hs
  exact ⟨h.upper.trans (h₀.trans (by gcongr)),h₂.trans (h₀.trans (by
    have := h.lower hi
    gcongr))⟩

#print axioms Stretch.upper
#print axioms Stretch.lower
#print axioms Stretch.speed_bounds
#print axioms Stretch.close
end Helmholtz.P1S4Arc
end
