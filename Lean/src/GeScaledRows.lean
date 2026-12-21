import GeSpaceRows

/-!
Appendix B.2, lines 2990–2997. Classification C.
Use h^|w| / h² on spatial derivatives of the defect. A spatial
derivative of a slot paired with a position variation costs exactly
one factor 1/h. The first-order slots give h⁻¹ times the gradient.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def scale (h : ℝ) (w : Indices) := h^w.length / h^2

def normalized (M : MetricFamily) (h : ℝ) (i : ℕ) (w : Indices) (q : Point) :=
  scale h w * slot (defect M) i w q

def clocked (M : MetricFamily) (h : ℝ) (y : ℝ → Plane) (i : ℕ) (w : Indices)
    (s : ℝ) := normalized M h i w (y s,s)

def smallRows (J : ℕ) (M : MetricFamily) (C h : ℝ) : Prop :=
  ∀ i ≤ J+1, ∀ w : Indices, i+w.length ≤ J+2 →
    ∀ z ∈ U, ∀ s ∈ Window, |normalized M h i w (z,s)| ≤ C*h

variable {μ : MetricJet} {M : MetricFamily} {h m C : ℝ} {J i : ℕ} {w : Indices}
  {z : Plane} {s : ℝ}

theorem WindowC.defect_at (hc : WindowC J M) (hz : z ∈ U) (hs : s ∈ Window) :
    NearC J (defect M) (z,s) := by
  filter_upwards [hc z hz s hs] with y hy
  exact hy.sub contDiffAt_const

theorem scaled_order (hh : h ∈ Ioo 0 1) (hm : 5 ≤ m) (w : Indices) :
    scale h w * h^(m-1-(w.length:ℝ)) ≤ h := by
  have ha : h^(w.length:ℝ) = h^w.length := Real.rpow_natCast _ _
  have hs : h^w.length * h^(m-1-(w.length:ℝ)) = h^(m-1) := by
    rw [← ha,← Real.rpow_add hh.1]
    congr 1
    ring
  have hn := Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le
    (by linarith : (3:ℝ) ≤ m-1)
  have h₃ : h^(3:ℝ) = h^3 := by exact_mod_cast Real.rpow_natCast h 3
  rw [h₃] at hn
  unfold scale
  rw [div_mul_eq_mul_div,hs]
  exact (div_le_iff₀ (pow_pos hh.1 2)).mpr (hn.trans_eq (by ring))

theorem scaled_rows (hc : MetricSmooth J μ) (hb : scaledBound J μ C h m)
    (hm : 5 ≤ m) (hC : 0 < C) (hh : h ∈ Ioo 0 1) :
    smallRows J (scaledMetric μ J h) C h := by
  intro i hi w hw z hz s hs
  have h₀ := (scaled_window hc h).defect_at hz hs
  have hd := slot_bound h₀ (show i+w.length ≤ J+3 by omega)
  have h₁ : |slot (defect (scaledMetric μ J h)) i w (z,s)| ≤
      C*h^(m-1-(w.length:ℝ)) :=
    hd.trans (hb i hi _ (by omega) z hz s (window_abs hs))
  have hp : 0 ≤ scale h w := div_nonneg (pow_nonneg hh.1.le _) (sq_nonneg _)
  rw [normalized,abs_mul,abs_of_nonneg hp]
  calc
    _ ≤ scale h w * (C*h^(m-1-(w.length:ℝ))) := mul_le_mul_of_nonneg_left h₁ hp
    _ = C * (scale h w * h^(m-1-(w.length:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_order hh hm w) hC.le

theorem normalized_empty (M : MetricFamily) (hh : 0 < h) (z : Plane) (s : ℝ) :
    1 + h^2 * normalized M h 0 [] (z,s) = M z s := by
  change 1 + h^2 * (h^0/h^2 * (M z s-1)) = M z s
  field_simp
  ring

theorem normalized_single (hc : WindowC (J+3) M) (hz : z ∈ U) (hs : s ∈ Window)
    (hh : 0 < h) (l : Fin 2) :
    h * normalized M h 0 [l] (z,s) = fderiv ℝ (familyAt M s) z (basisVec l) := by
  have h₁ := hc.defect_at hz hs
  have h₂ : DifferentiableAt ℝ (familyAt M s) z :=
    ((hc z hz s hs).space_real.diff (by omega))
  have hd := axis_real (h₁.diff (by omega)) l
  have hd' : axis (defect M) (spatialVec l) (z,s) =
      fderiv ℝ (familyAt M s) z (basisVec l) := by
    rw [← hd]
    exact congrArg (fun L : Plane →L[ℝ] ℝ ↦ L (basisVec l))
      (h₂.hasFDerivAt.sub_const 1).fderiv
  change h * (h^1/h^2 * axis (defect M) (spatialVec l) (z,s)) = _
  rw [hd']
  field_simp

#print axioms WindowC.defect_at
#print axioms scaled_order
#print axioms scaled_rows
#print axioms normalized_empty
#print axioms normalized_single
end Helmholtz.Concentration.BTwo.Ge
end
