import ProfileFamily

/-!
# Non-grazing endpoint charts for circular boundary data

Class C, Lemma 5.9, transfer of the exceptional set of Lemma B.1.
For the line y = p + σ x, increasing x fixes an orientation.
The angles below are real lifts. The two output coordinates are
arclengths R φ. The density is for arclength
product measure. Vertical lines need a separate null-set argument.

This module computes the pointwise Jacobians. Applying change of
variables to actual measurable boundary sets remains a separate step.
-/

noncomputable section
namespace Helmholtz.Concentration.Lines.CircleChart

/-- Signed distance divided by the radius, followed by arcsine. -/
def tilt (R σ p : ℝ) : ℝ :=
  Real.arcsin ((p / Real.sqrt (1+σ^2)) / R)

def phiPlus (R σ p : ℝ) : ℝ := Real.arctan σ + tilt R σ p
def phiMinus (R σ p : ℝ) : ℝ := Real.arctan σ + Real.pi - tilt R σ p

def arcPlus (R σ p : ℝ) : ℝ := R * phiPlus R σ p
def arcMinus (R σ p : ℝ) : ℝ := R * phiMinus R σ p

/-- Rows correspond to the two endpoints. Columns are σ and p. -/
def partialDet (f g : ℝ → ℝ → ℝ) (σ p : ℝ) : ℝ :=
  deriv (fun x => f x p) σ * deriv (fun y => g σ y) p -
  deriv (fun y => f σ y) p * deriv (fun x => g x p) σ

def arcJac (R σ p : ℝ) : ℝ :=
  |partialDet (arcPlus R) (arcMinus R) σ p|

def reverseArcJac (R σ p : ℝ) : ℝ :=
  |partialDet (arcMinus R) (arcPlus R) σ p|

variable {R σ p r : ℝ}

theorem chord_positive {s : ℝ} (hs : |s| < R) : 0 < R^2 - s^2 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hs
  nlinarith [mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁)]

theorem normalized_lt {s : ℝ} (hR : 0 < R) (hs : |s| < R) : |s/R| < 1 := by
  rw [abs_div, abs_of_pos hR, div_lt_iff₀ hR, one_mul]
  exact hs

theorem normalized_sqrt {s : ℝ} (hR : 0 < R) (hs : |s| < R) :
    Real.sqrt (1 - (s/R)^2) = Real.sqrt (R^2-s^2) / R := by
  have he : 1 - (s/R)^2 = (R^2-s^2)/R^2 := by field_simp <;> ring
  rw [he, Real.sqrt_div (chord_positive hs).le, Real.sqrt_sq hR.le]

/-- The derivative is used only in the interior of the principal branch. -/
theorem arcsin_interior {x : ℝ} (hx : |x| < 1) :
    HasDerivAt Real.arcsin (1 / Real.sqrt (1-x^2)) x := by
  obtain ⟨hm,hp⟩ := abs_lt.mp hx
  have h₁ : x ≠ -1 := ne_of_gt hm
  have h₂ : x ≠ 1 := ne_of_lt hp
  first
  | apply Real.hasDerivAt_arcsin <;> assumption
  | rw [one_div]
    apply Real.hasDerivAt_arcsin <;> assumption

theorem tilt_offset (hR : 0 < R) (hs : |p / Real.sqrt (1+σ^2)| < R) :
    HasDerivAt (fun y => tilt R σ y)
      (1 / (Real.sqrt (R^2 - (p / Real.sqrt (1+σ^2))^2) * Real.sqrt (1+σ^2))) p := by
  have hq : 0 < Real.sqrt (1+σ^2) := by positivity
  have hℓ := Real.sqrt_pos.mpr (chord_positive hs)
  have hy := ((hasDerivAt_id' p).div_const (Real.sqrt (1+σ^2))).div_const R
  have h := (arcsin_interior (normalized_lt hR hs)).comp p hy
  refine h.congr_deriv ?_
  rw [normalized_sqrt hR hs]
  field_simp <;> ring

/-- The derivative in σ is needed for both rows but cancels exactly. -/
theorem tilt_slope (hR : 0 < R) (hs : |p / Real.sqrt (1+σ^2)| < R) :
    DifferentiableAt ℝ (fun x => tilt R x p) σ := by
  have hinner : DifferentiableAt ℝ
      (fun x : ℝ => (p / Real.sqrt (1+x^2)) / R) σ := by
    fun_prop (disch := positivity)
  exact ((arcsin_interior (normalized_lt hR hs)).comp σ hinner.hasDerivAt).differentiableAt

/-- The four derivatives are obtained from the actual arclength maps.
The contribution of ∂σ tilt disappears before any inequality is used. -/
theorem signed_determinant (hR : 0 < R) (hs : |p / Real.sqrt (1+σ^2)| < R) :
    partialDet (arcPlus R) (arcMinus R) σ p =
      -(2 * R^2 / (Real.sqrt (R^2 - (p / Real.sqrt (1+σ^2))^2) *
        (Real.sqrt (1+σ^2))^3)) := by
  let q := Real.sqrt (1+σ^2)
  let L := Real.sqrt (R^2 - (p / Real.sqrt (1+σ^2))^2)
  let b := deriv (fun x => tilt R x p) σ
  have hq : 0 < q := by unfold q; positivity
  have hq2 : q^2 = 1+σ^2 := Real.sq_sqrt (by positivity)
  have hL : 0 < L := Real.sqrt_pos.mpr (chord_positive hs)
  have hθ : HasDerivAt Real.arctan (1/q^2) σ := by
    rw [hq2]
    simpa only [one_div] using Real.hasDerivAt_arctan σ
  have hx := (tilt_slope hR hs).hasDerivAt
  have hy := tilt_offset hR hs
  have h₁ : HasDerivAt (fun x => arcPlus R x p) (R * (1/q^2 + b)) σ :=
    (hθ.add hx).const_mul R
  have h₂ : HasDerivAt (fun x => arcMinus R x p) (R * ((1/q^2 + 0) - b)) σ :=
    ((hθ.add (hasDerivAt_const σ Real.pi)).sub hx).const_mul R
  have h₃ : HasDerivAt (fun y => arcPlus R σ y) (R * (0 + 1/(L*q))) p :=
    ((hasDerivAt_const p (Real.arctan σ)).add hy).const_mul R
  have h₄ : HasDerivAt (fun y => arcMinus R σ y) (R * (0 - 1/(L*q))) p :=
    ((hasDerivAt_const p (Real.arctan σ + Real.pi)).sub hy).const_mul R
  unfold partialDet
  rw [h₁.deriv, h₄.deriv, h₃.deriv, h₂.deriv]
  change R * (1/q^2 + b) * (R * (0 - 1/(L*q))) -
    R * (0 + 1/(L*q)) * (R * ((1/q^2 + 0) - b)) = -(2*R^2 / (L*q^3))
  field_simp <;> ring

theorem one_ordering (hR : 0 < R) (hs : |p / Real.sqrt (1+σ^2)| < R) :
    arcJac R σ p =
      2 * R^2 / (Real.sqrt (R^2 - (p / Real.sqrt (1+σ^2))^2) *
        (Real.sqrt (1+σ^2))^3) := by
  rw [arcJac, signed_determinant hR hs, abs_neg, abs_of_nonneg (by positivity)]

theorem reverse_eq (R σ p : ℝ) : reverseArcJac R σ p = arcJac R σ p := by
  have he : partialDet (arcMinus R) (arcPlus R) σ p =
      -partialDet (arcPlus R) (arcMinus R) σ p := by
    unfold partialDet
    ring
  rw [reverseArcJac, arcJac, he, abs_neg]

/-- Sum of the densities of both endpoint orders. -/
theorem two_orderings (hR : 0 < R) (hs : |p / Real.sqrt (1+σ^2)| < R) :
    arcJac R σ p + reverseArcJac R σ p =
      4 * R^2 / (Real.sqrt (R^2 - (p / Real.sqrt (1+σ^2))^2) *
        (Real.sqrt (1+σ^2))^3) := by
  rw [reverse_eq, one_ordering hR hs]
  ring

/-- A single constant works over all slopes and intercepts whose chord
meets the closed disk of radius r. There is no restriction on the slope. -/
theorem two_orderings_bound (hR : 0 < R) (hr : r < R)
    (hs : |p / Real.sqrt (1+σ^2)| ≤ r) :
    arcJac R σ p + reverseArcJac R σ p ≤
      4 * R^2 / Real.sqrt (R^2-r^2) := by
  have hr₀ := (abs_nonneg _).trans hs
  have hpos : 0 < Real.sqrt (R^2-r^2) := Real.sqrt_pos.mpr
    (chord_positive (show |r| < R by rwa [abs_of_nonneg hr₀]))
  have hdist : (p / Real.sqrt (1+σ^2))^2 ≤ r^2 := by
    rw [sq_le_sq, abs_of_nonneg hr₀]
    exact hs
  have hq : 1 ≤ Real.sqrt (1+σ^2) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg σ) : (1:ℝ) ≤ 1+σ^2)
  rw [two_orderings hR (hs.trans_lt hr)]
  apply div_le_div_of_nonneg_left (by positivity) hpos
  exact (Real.sqrt_le_sqrt (sub_le_sub_left hdist (R^2))).trans
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hq))

#print axioms chord_positive
#print axioms normalized_lt
#print axioms normalized_sqrt
#print axioms arcsin_interior
#print axioms tilt_offset
#print axioms tilt_slope
#print axioms signed_determinant
#print axioms one_ordering
#print axioms reverse_eq
#print axioms two_orderings
#print axioms two_orderings_bound

end Helmholtz.Concentration.Lines.CircleChart
end
