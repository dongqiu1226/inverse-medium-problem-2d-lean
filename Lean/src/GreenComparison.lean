import GreenRowProduct

/- The same pole, same Lebesgue normalization and outgoing sign are
required on the original and smoothed sides. A separate scalar λ covers
both a point mass and its semiclassical rescaling. No kernel existence,
jump formula or row bound is bundled with this definition. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.LocalResolvent
open Virial

open scoped ComplexConjugate

def poleRows (m : Density) (h R : ℝ) («λ₀» : ℂ) (G : Plane → Wave) : Prop :=
  ∀ x ∈ closedBall (0:Plane) R, squareOn R (G x) ∧
    equation h m (G x) (fun φ => «λ₀»*φ x) ∧ radiates h (G x)

def rowConclusion (R a : ℝ) (u v p q : Wave) : Prop :=
  let F := fun y => ‖v y * conj (q y) - u y * conj (p y)‖
  let B := fun y => |(v y).im*(q y).im - (u y).im*(p y).im|
  let M := 4*a*(mass R u + mass R p)
  (Integrable F (diskMeasure R) ∧ (∫ y, F y ∂diskMeasure R) ≤ M) ∧
    (Integrable B (diskMeasure R) ∧ (∫ y, B y ∂diskMeasure R) ≤ M)

theorem row_comparison {R a : ℝ} {u v p q : Wave} (ha : 0 < a)
    (hu : squareOn R u) (hv : squareOn R v) (hp : squareOn R p) (hq : squareOn R q)
    (h₁ : mass R (v-u) ≤ 4*a^2*mass R u)
    (h₂ : mass R (q-p) ≤ 4*a^2*mass R p)
    (h₃ : mass R q ≤ 4*mass R p) :
    rowConclusion R a u v p q := by
  have hconj (w : Wave) (hw : squareOn R w) :
      AEStronglyMeasurable (fun y => conj (w y)) (diskMeasure R) :=
    Complex.continuous_conj.comp_aestronglyMeasurable hw.1
  have him (w : Wave) (hw : squareOn R w) :
      AEStronglyMeasurable (fun y => (w y).im) (diskMeasure R) :=
    Complex.continuous_im.comp_aestronglyMeasurable hw.1
  constructor
  · refine product_row_estimate ha hu hv hp hq h₁ h₂ h₃ ?_ (fun _ => norm_nonneg _)
      (fun y => conjugate_gap (u y) (v y) (p y) (q y))
    exact ((hv.1.mul (hconj q hq)).sub (hu.1.mul (hconj p hp))).norm
  refine product_row_estimate ha hu hv hp hq h₁ h₂ h₃ ?_ (fun _ => abs_nonneg _)
    (fun y => imaginary_gap (u y) (v y) (p y) (q y))
  simpa only [Real.norm_eq_abs, Pi.mul_apply, Pi.sub_apply] using! (((him v hv).mul (him q hq)).sub ((him u hu).mul (him p hp))).norm

theorem common_rows {R h a : ℝ} {m₁ m₂ n₁ n₂ : Density} {u v p q : Plane → Wave}
    {«λ₁» «λ₂» : ℂ} (ha : 0 < a)
    (hu : poleRows m₁ h R «λ₁» u) (hv : poleRows n₁ h R «λ₁» v)
    (hp : poleRows m₂ h R «λ₂» p) (hq : poleRows n₂ h R «λ₂» q)
    (h₁ : ∀ (L : Wave → ℂ) (z U V : Wave), squareOn R U → squareOn R V →
      equation h m₁ U L → equation h n₁ V L → radiates h (U-z) → radiates h (V-z) →
      mass R V ≤ 4*mass R U ∧ mass R (V-U) ≤ 4*a^2*mass R U)
    (h₂ : ∀ (L : Wave → ℂ) (z U V : Wave), squareOn R U → squareOn R V →
      equation h m₂ U L → equation h n₂ V L → radiates h (U-z) → radiates h (V-z) →
      mass R V ≤ 4*mass R U ∧ mass R (V-U) ≤ 4*a^2*mass R U) :
    ∀ x ∈ closedBall (0:Plane) R, rowConclusion R a (u x) (v x) (p x) (q x) := by
  intro x hx
  obtain ⟨hu₀,hu₁,hu₂⟩ := hu x hx
  obtain ⟨hv₀,hv₁,hv₂⟩ := hv x hx
  obtain ⟨hp₀,hp₁,hp₂⟩ := hp x hx
  obtain ⟨hq₀,hq₁,hq₂⟩ := hq x hx
  obtain ⟨_,hd⟩ := h₁ _ 0 _ _ hu₀ hv₀ hu₁ hv₁ (by simpa using hu₂) (by simpa using hv₂)
  obtain ⟨hb,he⟩ := h₂ _ 0 _ _ hp₀ hq₀ hp₁ hq₁ (by simpa using hp₂) (by simpa using hq₂)
  exact row_comparison ha hu₀ hv₀ hp₀ hq₀ hd he hb

#print axioms row_comparison
#print axioms common_rows
end Helmholtz.Concentration.LocalResolvent
end
