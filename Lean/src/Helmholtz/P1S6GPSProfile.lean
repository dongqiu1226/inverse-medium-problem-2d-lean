import Helmholtz.P1S6Perturbed

/-! Lemma 6.3, lines 2513–2555. Class C. Condition 2.4 of Graham–Pembery–Spence on an open parameter interval. Interpolating between the background and the larger slab gives an explicit positive margin. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

structure GPSProfile (v : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ v
  outside : ∀ z, 1/2 < ‖z‖ → v z = 0
  range : ∀ z, 1/2 ≤ 1 + v z ∧ 1 + v z ≤ 1
  radial : ∀ z, 1/8 ≤ 1 + v z + fderiv ℝ v z z

def profileV (N u : ℝ) := fun z => M.r z + u * M.Q N z

theorem profile_margin (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℝ, A ≤ N → ∀ b : ℝ, |b| ≤ (3/2)*(N^3)⁻¹ →
      GPSProfile (M.profileV N b) := by
  obtain ⟨A,hA,h⟩ := M.admissible bg
  refine ⟨A,hA,fun N hN b hu => ?_⟩
  have h₁ := h N hN b (by linarith [abs_nonneg b])
  have h₂ := h N hN (4/3*b) (by rw [abs_mul,abs_of_pos (by norm_num : 0 < (4:ℝ)/3)];linarith)
  have he (z : E) : 1+M.profileV N b z = medium M.r (M.Q N) b z := by
    rw [profileV,medium,add_assoc]
  constructor
  · exact M.sr.add (contDiff_const.mul (M.sq N))
  · intro z hz
    have hr : M.r z = 0 := Classical.byContradiction fun h => hz.not_ge (hb z h)
    rw [profileV,hr,h₁.support z hz,mul_zero,zero_add]
  · intro z
    rw [he]
    exact h₁.range z
  intro z
  have hd : fderiv ℝ (M.profileV N b) z = fderiv ℝ M.r z + b • fderiv ℝ (M.Q N) z :=
    (((M.sr.differentiable (by simp)) z).hasFDerivAt.add
      (((M.sq N).differentiable (by simp) z).hasFDerivAt.const_smul b)).fderiv
  have hs := h₂.radial z
  have ht := bg.radial z
  rw [medium,push,inner_add_right,real_inner_smul_right,riesz_inner,riesz_inner] at hs
  rw [riesz_inner] at ht
  have hh := (h₁.range z).2
  rw [medium] at hh
  rw [he,medium,hd,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  linarith

omit [FiniteDimensional ℝ E] in
theorem gps_empty : GPSProfile (fun _ : E => 0) := by
  exact ⟨contDiff_const,fun _ _ => rfl,fun _ => by norm_num,fun _ => by norm_num⟩

#print axioms GPSProfile
#print axioms profile_margin
#print axioms gps_empty
end Model
end Helmholtz.Instability.P1Flow

