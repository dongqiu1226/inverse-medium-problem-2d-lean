import FinishAData

/-! Proposition 4.1 for an arbitrary annular symbol. The initial
parametrix selects a single radial plateau. Its action at three
scales covers the whole annulus [1/2,4]. No radial symmetry or
smoothness of the requested multiplier is needed for this step. -/
noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.Main
namespace Helmholtz.Nontrapping.ShellGain.Annulus
open LongChain

variable {S : Set Medium} {F : Forward} {T : ℝ → Op} {φ : Plane → ℂ}
    {m n : Medium} {M B h : ℝ}

def Annular (φ : Plane → ℂ) :=
  ∀ ξ, φ ξ ≠ 0 → ‖ξ‖ ∈ Icc (1/2:ℝ) 4

theorem dominates (Z : RadialBlocks S F) (ha : Annular φ)
    (hb : ∀ ξ, ‖φ ξ‖ ≤ B) (hh : 0 < h) (ξ : ℂ) (f : ℂ → ℂ) :
    density (fun z => φ (h • chart.symm z) * f z) ξ ≤ B^2 *
      (density (fun z => Z.ℓ (h/2 * ‖z‖) * f z) ξ +
        density (fun z => Z.ℓ (h * ‖z‖) * f z) ξ +
        density (fun z => Z.ℓ (2*h * ‖z‖) * f z) ξ) := by
  simp only [density,norm_mul,mul_pow]
  by_cases hz : φ (h • chart.symm ξ) = 0
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  have hr := ha _ hz
  rw [norm_smul,Real.norm_of_nonneg hh.le,chart.symm.norm_map,mem_Icc] at hr
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb _) 2)
    (sq_nonneg _)).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases le_total (h*‖ξ‖) 1 with hu|hu
  · rw [Z.one _ (show 2*h*‖ξ‖ ∈ Icc (1:ℝ) 2 by constructor <;> nlinarith [hr.1]),
      norm_one,one_pow,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  rcases le_total (h*‖ξ‖) 2 with ht|ht
  · rw [Z.one _ ⟨hu,ht⟩,norm_one,one_pow,one_mul]
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  rw [Z.one _ (show h/2*‖ξ‖ ∈ Icc (1:ℝ) 2 by constructor <;> nlinarith [hr.2]),
    norm_one,one_pow,one_mul]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem norm_three (Z : RadialBlocks S F) (ha : Annular φ) (hB : 0 < B)
    (hb : ∀ ξ, ‖φ ξ‖ ≤ B) (ht : SymbolOf T φ) (hm : m ∈ S) (hn : n ∈ S)
    (hh : 0 < h) (hu : ∀ s ∈ Icc (h/2) (2*h), ‖Z.op m n s‖ ≤ M) :
    ‖T h (contrast m n)‖ ≤ 3*B*M := by
  have h₁ := hu (h/2) ⟨le_rfl,by linarith⟩
  have h₂ := hu h ⟨by linarith,by linarith⟩
  have h₃ := hu (2*h) ⟨by linarith,le_rfl⟩
  have hM := (norm_nonneg _).trans h₂
  have hs : AngularRepresentative (T h (contrast m n))
      (fun ξ => φ (h • chart.symm ξ) * mediumProfile m n ξ) := by
    filter_upwards [angular_action ht hh (contrast m n),profile_rep m n] with ξ hx hy
    change φ (h • chart.symm (chart ξ)) * mediumProfile m n (chart ξ) =
      ang (T h (contrast m n)) ξ
    rw [chart.symm_apply_apply,hx,hy]
    <;> rfl
  obtain ⟨hi,he⟩ := angular_energy hs
  obtain ⟨i₁,e₁⟩ := angular_energy (Z.multiplier m hm n hn (h/2) (by positivity))
  obtain ⟨i₂,e₂⟩ := angular_energy (Z.multiplier m hm n hn h hh)
  obtain ⟨i₃,e₃⟩ := angular_energy (Z.multiplier m hm n hn (2*h) (by positivity))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3*B*M)).mp
  rw [he]
  apply (integral_mono hi (((i₁.fun_add i₂).fun_add i₃).const_mul (B^2))
    (fun ξ => dominates Z ha hb hh ξ _)).trans
  rw [integral_const_mul,integral_add (i₁.fun_add i₂) i₃,
    integral_add i₁ i₂,← e₁,← e₂,← e₃]
  calc
    _ ≤ B^2 * (M^2 + M^2 + M^2) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ _)
        (pow_le_pow_left₀ (norm_nonneg _) h₂ _))
        (pow_le_pow_left₀ (norm_nonneg _) h₃ _)) (sq_nonneg _)
    _ ≤ _ := by nlinarith [sq_nonneg (B*M)]

end Helmholtz.Nontrapping.ShellGain.Annulus
end
