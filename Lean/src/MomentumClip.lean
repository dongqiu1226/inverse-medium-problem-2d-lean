import PicardStability
import VirialEscape

/- A globally Lipschitz extension for all initial data on H=1.
Only the momentum in the velocity is truncated. On the energy
surface the force is m⁻¹ Dm. The extension need not be Hamiltonian
outside this surface. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

def clip (R : ℝ) (p : Plane) := (R / max R ‖p‖) • p

theorem clip_small {R : ℝ} (hR : 0 < R) {p : Plane} (h : ‖p‖ ≤ R) :
    clip R p = p := by simp [clip,max_eq_left h,hR.ne']

theorem clip_norm {R : ℝ} (hR : 0 < R) (p : Plane) : ‖clip R p‖ ≤ R := by
  have ha : 0 < max R ‖p‖ := hR.trans_le (le_max_left _ _)
  rw [clip,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ ha]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

theorem clip_lip {R : ℝ} (hR : 0 < R) (p q : Plane) :
    ‖clip R p - clip R q‖ ≤ 2*‖p-q‖ := by
  let a := max R ‖p‖
  let b := max R ‖q‖
  have ha : R ≤ a := le_max_left _ _
  have hb : R ≤ b := le_max_left _ _
  have ha' := hR.trans_le ha
  have hb' := hR.trans_le hb
  have hp : ‖p‖ ≤ a := le_max_right _ _
  have hq : ‖q‖ ≤ b := le_max_right _ _
  have hd : |b-a| ≤ ‖p-q‖ := by
    have hu := norm_sub_norm_le p q
    have hv := norm_sub_norm_le q p
    rw [norm_sub_rev] at hv
    have hu' : a ≤ b+‖p-q‖ :=
      max_le (hb.trans (le_add_of_nonneg_right (norm_nonneg _))) (by linarith)
    have hv' : b ≤ a+‖p-q‖ :=
      max_le (ha.trans (le_add_of_nonneg_right (norm_nonneg _))) (by linarith)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he : clip R p - clip R q =
      (R/a) • (p-q) + ((b-a)/a) • clip R q := by
    have hs : (b-a)/a * (R/b) = R/a - R/b := by field_simp <;> ring
    change (R/a) • p - (R/b) • q =
      (R/a) • (p-q) + ((b-a)/a) • (R/b) • q
    rw [smul_smul,hs,sub_smul,smul_sub]
    abel
  have h₁ : |R/a| ≤ 1 := by
    rw [abs_of_pos (by positivity),div_le_iff₀ ha',one_mul]
    exact ha
  have h₂ : |(b-a)/a| *‖clip R q‖ ≤ ‖p-q‖ := by
    rw [abs_div,abs_of_pos ha',div_mul_eq_mul_div,div_le_iff₀ ha']
    exact mul_le_mul hd ((clip_norm hR q).trans ha) (norm_nonneg _) (norm_nonneg _)
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right h₁ (norm_nonneg (p-q))]

def riesz (A : Plane →L[ℝ] ℝ) : Plane :=
  (InnerProductSpace.toDual ℝ Plane).symm A

theorem riesz_inner (A : Plane →L[ℝ] ℝ) (v : Plane) :
    inner ℝ v (riesz A) = A v := by
  rw [real_inner_comm]
  change (InnerProductSpace.toDual ℝ Plane) ((InnerProductSpace.toDual ℝ Plane).symm A) v = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem riesz_dist (A B : Plane →L[ℝ] ℝ) :
    ‖riesz A-riesz B‖ = ‖A-B‖ := by
  unfold riesz
  rw [← map_sub,LinearIsometryEquiv.norm_map]

def speed (m : Plane → ℝ) (R : ℝ) (x p : Plane) :=
  (2/m x) • clip R p

def force (m : Plane → ℝ) (x : Plane) :=
  riesz ((1/m x) • fderiv ℝ m x)

def field (m : Plane → ℝ) (R : ℝ) (z : Plane × Plane) :=
  (speed m R z.1 z.2,force m z.1)

theorem force_inner (m : Plane → ℝ) (x v : Plane) :
    inner ℝ v (force m x) = (1/m x) * fderiv ℝ m x v := by
  rw [force,riesz_inner,ContinuousLinearMap.smul_apply,smul_eq_mul]

#print axioms clip_small
#print axioms clip_norm
#print axioms clip_lip
#print axioms riesz_inner
#print axioms riesz_dist
#print axioms force_inner
end Helmholtz.Concentration.Virial
end
