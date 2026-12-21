import CoChordMap

/-! Paper 3169–3183. Uniform separation from tangency and an explicit
choice of orientation for the nearly horizontal chords. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair

open Helmholtz.Concentration.Lines Helmholtz.Concentration.Lines.Endpoint

def along (z : Plane) (θ : ℝ) := z 0 * Real.cos θ + z 1 * Real.sin θ

theorem orthogonal_split (z : Plane) (θ : ℝ) :
    (along z θ)^2 + (intercept z θ)^2 = ‖z‖^2 := by
  rw [plane_norm_square]
  unfold along intercept
  linear_combination ((z 0)^2 + (z 1)^2) * Real.sin_sq_add_cos_sq θ

theorem horizontal_coordinate (z : Plane) (θ : ℝ) :
    z 0 = along z θ * Real.cos θ - intercept z θ * Real.sin θ := by
  unfold along intercept
  linear_combination -(z 0) * Real.sin_sq_add_cos_sq θ

theorem along_separation {z z' : Plane} {θ : ℝ} (ha : aligned z z' θ) :
    along z' θ - along z θ = ‖z'-z‖ := by
  obtain ⟨hc,hs⟩ := aligned_components ha
  unfold along
  linear_combination ‖z'-z‖ * Real.sin_sq_add_cos_sq θ -
    Real.cos θ * hc - Real.sin θ * hs

theorem chord_coordinates {z z' : Plane} {θ : ℝ}
    (hz : ‖z‖ = 1/3) (hz' : ‖z'‖ = 1/3) (hne : z ≠ z')
    (ha : aligned z z' θ) (hp : |intercept z θ| ≤ 1/5) :
    1/2 ≤ ‖z'-z‖ ∧ along z θ = -(‖z'-z‖/2) ∧ along z' θ = ‖z'-z‖/2 := by
  have hs := along_separation ha
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have h1 := orthogonal_split z θ
  have h2 := orthogonal_split z' θ
  rw [hz] at h1
  rw [hz', common_intercept ha] at h2
  have symm : along z' θ + along z θ = 0 := by
    have he : (along z' θ - along z θ)*(along z' θ + along z θ) = 0 := by
      nlinarith
    exact (mul_eq_zero.mp he).resolve_left (by linarith)
  have he : along z θ = -(‖z'-z‖/2) := by linarith
  refine ⟨?_,he,by linarith⟩
  rw [he] at h1
  have hb := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hb
  nlinarith

theorem near_horizontal {z z' : Plane} {θ c : ℝ} (hc : c < 1/32)
    (hz : ‖z‖ = 1/3) (hz' : ‖z'‖ = 1/3) (hne : z ≠ z')
    (ha : aligned z z' θ) (hp : |intercept z θ| ≤ 1/5)
    (hs : |Real.sin θ| < 1/8) (hr : 0 < Real.cos θ) :
    z 0 < -c ∧ c < z' 0 := by
  obtain ⟨hl,h1,h2⟩ := chord_coordinates hz hz' hne ha hp
  have hcos : 1/2 < Real.cos θ := by
    obtain ⟨hs₁,hs₂⟩ := abs_lt.mp hs
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hb : |intercept z θ * Real.sin θ| ≤ 1/5 * (1/8) := by
    rw [abs_mul]
    exact mul_le_mul hp hs.le (abs_nonneg _) (by norm_num)
  rw [horizontal_coordinate z θ,horizontal_coordinate z' θ,h1,h2,common_intercept ha]
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  constructor <;> nlinarith

theorem either_orientation {z z' : Plane} {θ c : ℝ} (hc : c < 1/32)
    (hz : ‖z‖ = 1/3) (hz' : ‖z'‖ = 1/3) (hne : z ≠ z')
    (ha : aligned z z' θ) (hp : |intercept z θ| ≤ 1/5)
    (hs : |Real.sin θ| < 1/8) (hn : Real.cos θ ≠ 0) :
    (z 0 < -c ∧ c < z' 0) ∨ (z' 0 < -c ∧ c < z 0) := by
  rcases lt_or_gt_of_ne hn with h|h
  · have hd : direction (θ+Real.pi) = -direction θ := by
      ext i
      fin_cases i <;> simp [direction,Real.cos_add_pi,Real.sin_add_pi]
    have hr : aligned z' z (θ+Real.pi) := by
      unfold aligned
      rw [hd,norm_sub_rev,smul_neg,show ‖z'-z‖ • direction θ = z'-z from ha,neg_sub]
    apply Or.inr
    apply near_horizontal hc hz' hz hne.symm hr
    · rwa [reverse_intercept,common_intercept ha,abs_neg]
    · rwa [Real.sin_add_pi,abs_neg]
    simpa [Real.cos_add_pi] using h
  exact Or.inl (near_horizontal hc hz hz' hne ha hp hs h)

#print axioms orthogonal_split
#print axioms horizontal_coordinate
#print axioms along_separation
#print axioms chord_coordinates
#print axioms near_horizontal
#print axioms either_orientation
end Helmholtz.Concentration.MetricPair
end
