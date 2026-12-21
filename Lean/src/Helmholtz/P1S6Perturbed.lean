import Helmholtz.P1S6Background

/-! Lemma 6.3, lines 2513–2555. Class C. No separate perturbed-geometry hypothesis. The radial inequality, speed and support assumptions hold simultaneously on twice the required slab. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

theorem admissible (bg : M.Background) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℝ, A ≤ N → ∀ b : ℝ, |b| ≤ 2*(N^3)⁻¹ → M.Admissible N b := by
  obtain ⟨δ,hδ,hδ',h⟩ := M.margin bg
  obtain ⟨C,hC,hq⟩ := ripple_bound M.norm M.sc M.cc 1
  refine ⟨max 1 (16*C/δ),le_max_left _ _,fun N hN b hb => ?_⟩
  have hn := (le_max_left _ _).trans hN
  have hC' := zero_le_one.trans hC
  have hs := slab_small hC' hδ hn ((le_max_right _ _).trans hN) hb
  have ha (z : E) : |b*M.Q N z| ≤ δ/8 := by
    have hz : ‖M.Q N z‖ ≤ C := by
      simpa only [Q,norm_iteratedFDeriv_zero,pow_zero,mul_one] using hq N hn 0 (by omega) z
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hz.trans (le_mul_of_one_le_right hC' hn)) (abs_nonneg b)).trans hs
  have hd (z : E) : ‖b • riesz E (fderiv ℝ (M.Q N) z)‖ ≤ δ/8 := by
    have hz : ‖fderiv ℝ (M.Q N) z‖ ≤ C*N := by
      simpa only [Q,norm_iteratedFDeriv_one,pow_one] using hq N hn 1 le_rfl z
    rw [norm_smul,Real.norm_eq_abs]
    have hv := ((riesz E).le_opNorm (fderiv ℝ (M.Q N) z)).trans (mul_le_of_le_one_left (norm_nonneg _) riesz_le)
    exact (mul_le_mul_of_nonneg_left (hv.trans hz) (abs_nonneg b)).trans hs
  constructor
  · intro z
    unfold medium
    by_cases hz : z ∈ tsupport M.χ
    · obtain ⟨hl,hu⟩ := h z hz
      obtain ⟨h₁,h₂⟩ := abs_le.mp (ha z)
      constructor <;> linarith
    rw [(M.q_locally_zero hz N).1,mul_zero,add_zero]
    exact ⟨(bg.range z).1.le,(bg.range z).2⟩
  · intro z
    have hv : |inner ℝ z (b • riesz E (fderiv ℝ (M.Q N) z))| ≤ δ/8 := by
      by_cases hz : z ∈ tsupport M.χ
      · exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) ((bg.inside z hz).1.trans
            (by norm_num))).trans (hd z))
      rw [(M.q_locally_zero hz N).2]
      simp only [map_zero,smul_zero,inner_zero_right,abs_zero]
      positivity
    unfold medium push
    rw [inner_add_right]
    linarith [bg.radial z,(abs_le.mp (ha z)).1,(abs_le.mp hv).1]
  · exact fun z hz => (M.q_locally_zero (fun he => (not_lt_of_ge (bg.inside z he).1) hz) N).1

#print axioms admissible
end Model
end Helmholtz.Instability.P1Flow

