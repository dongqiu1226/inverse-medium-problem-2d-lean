import GeWKBProjection

/-!
Lemma 5.2, lines 1529–1530. Classification C.
Apply with A = 1+2γ and B = b+γ/2. The second direction points from x
to the integration point z. The lower bound is uniform in z and x.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

theorem outer_positive {A B : ℝ} (hB : 0 ≤ B) (hAB : B < A)
    {z x Y : Plane} (hz : A ≤ ‖z‖) (hx : ‖x‖ ≤ B) (hY : ‖Y‖ = 1)
    (hray : ∃ w : Plane, ‖w‖ ≤ B ∧ ∃ t : ℝ, 0 < t ∧ z = w + t • Y) :
    0 < 2*(1-B^2/A^2) ∧
    2*(1-B^2/A^2) ≤ inner ℝ Y (Y + ‖z-x‖⁻¹ • (z-x)) := by
  obtain ⟨w,hw,t,ht,he⟩ := hray
  have ha := hB.trans_lt hAB
  have hz' := ha.trans_le hz
  have hz₀ := hAB.trans_le hz
  have hn : z ≠ x := by
    intro h
    exact hz₀.not_ge (by rwa [h])
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let U : Plane := ‖z-x‖⁻¹ • (z-x)
  have hU : ‖U‖ = 1 := by
    unfold U
    rw [norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd),inv_mul_cancel₀ hd.ne']
  have hu : z = x + ‖z-x‖ • U := by
    unfold U
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    abel
  have h₁ := radial_projection hB hz₀ hw hY ht he
  have h₂ := radial_projection hB hz₀ hx hU hd hu
  have h₃ := angle_projection hB hz₀ hY hU h₁ h₂
  have h₄ := div_le_div_of_nonneg_left (sq_nonneg B) (pow_pos ha 2)
    (pow_le_pow_left₀ ha.le hz 2)
  have h₅ : B^2/A^2 < 1 := (div_lt_one (pow_pos ha 2)).mpr (by nlinarith)
  refine ⟨by linarith,?_⟩
  calc
    _ ≤ 2*(1-B^2/‖z‖^2) := by linarith
    _ = 2*(‖z‖^2-B^2)/‖z‖^2 := by field_simp <;> ring
    _ ≤ _ := (div_le_iff₀ (pow_pos hz' 2)).mpr (h₃.trans_eq (mul_comm _ _))

#print axioms outer_positive
end Helmholtz.Paper.WKB
end
