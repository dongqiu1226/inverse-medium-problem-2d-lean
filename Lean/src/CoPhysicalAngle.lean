import CnCut

/- Uploaded lines 165 and 430. CircleL2 uses dθ and the synthesis
operator uses dθ/(2π). A row is represented by the conjugate total
field because the first slot of the inner product is conjugate linear.
The test below is the very same integral used by Lemma 2.2. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

abbrev Total := Plane → ℝ → ℂ
abbrev RowFamily := Plane → CircleL2

def anglesOf (u : Total) (r : RowFamily) (x : Plane) : Prop :=
  ∀ᵐ θ ∂ν, r x θ = conj (u x θ)

def angleMass (u : Total) (x : Plane) : ℝ :=
  (∫ θ, ‖u x θ‖^2 ∂ν) / (2*Real.pi)

def evalRow (r g : CircleL2) : ℂ := inner ℂ r g / ((2*Real.pi:ℝ):ℂ)

theorem angular_pairing {u : Total} {r : RowFamily} {x : Plane} (hr : anglesOf u r x)
    (g : CircleL2) :
    synthesisValue u g x = evalRow (r x) g := by
  unfold synthesisValue evalRow
  rw [MeasureTheory.L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hr] with θ h
  rw [h,RCLike.inner_apply]
  simp [mul_comm]

theorem angular_mass {u : Total} {r : RowFamily} {x : Plane} (hr : anglesOf u r x) :
    angleMass u x = ‖r x‖^2 / (2*Real.pi) := by
  have he : (∫ θ, ‖u x θ‖^2 ∂ν) = ‖r x‖^2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have hi : inner ℂ (r x) (r x) = ((‖r x‖^2:ℝ):ℂ) := by
      simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (r x)
    rw [← hi,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr] with θ h
    rw [h]
    simpa using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (conj (u x θ))).symm
  rw [angleMass,he]

theorem row_dual {r : CircleL2} {M : ℝ}
    (h : ∀ g, ‖evalRow r g‖ ≤ M * ‖g‖) :
    ‖r‖ ≤ 2*Real.pi*M ∨ r = 0 := by
  by_cases hz : r = 0
  · exact Or.inr hz
  left
  have hp := norm_pos_iff.mpr hz
  have hs := h r
  have hpi := Real.pi_pos
  have hr : inner ℂ r r = ((‖r‖^2:ℝ):ℂ) := by
    simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) r
  rw [evalRow,norm_div,hr] at hs
  have he₀ : ‖((2*Real.pi:ℝ):ℂ)‖ = 2*Real.pi := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have he₁ : ‖((‖r‖^2:ℝ):ℂ)‖ = ‖r‖^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change ‖((‖r‖^2:ℝ):ℂ)‖ / ‖((2*Real.pi:ℝ):ℂ)‖ ≤ M * ‖r‖ at hs
  rw [he₀,he₁,div_le_iff₀ (by positivity)] at hs
  apply le_of_mul_le_mul_right _ hp
  linarith

theorem row_dual_difference {u v : Total} {r s : RowFamily} {x : Plane} {M : ℝ}
    (hu : anglesOf u r x) (hv : anglesOf v s x) (hm : 0 ≤ M)
    (h : ∀ g : CircleL2, ‖synthesisValue u g x-synthesisValue v g x‖ ≤ M*‖g‖) :
    ‖r x - s x‖ ≤ 2*Real.pi*M := by
  have hd (g : CircleL2) : ‖evalRow (r x-s x) g‖ ≤ M*‖g‖ := by
    have he := h g
    rw [angular_pairing hu,angular_pairing hv,evalRow,evalRow,← sub_div,← inner_sub_left] at he
    exact he
  rcases row_dual hd with ha|hb
  · exact ha
  rw [hb,norm_zero]
  positivity

#print axioms angular_pairing
#print axioms angular_mass
#print axioms row_dual
#print axioms row_dual_difference
end Helmholtz.Paper.SmoothRows
end
