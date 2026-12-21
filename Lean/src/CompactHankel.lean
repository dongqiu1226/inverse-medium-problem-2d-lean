import CoHankelProfile
import HourDWeak
import HourSource

/-! Uniform exterior expansion for a compact volume source.
With s=1/r the phase difference has a smooth rationalized expression.
We use a fixed box of three real variables, with p the projection of
the source onto the observation direction and q the squared radius. -/
noncomputable section
namespace Helmholtz.HourD.Exterior
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology Real
open Helmholtz.Data (Plane)
open Helmholtz.Acoustic (direction unit_direction demodulated expansion)
open Helmholtz.Direct.Comparison (freeKernel freeField)
open Helmholtz.Paper.Window (HankelProfile)

abbrev Param := ℝ × ℝ × ℝ
def box : Set Param :=
  Icc (0:ℝ) (1/4) ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
def square (z : Param) := 1 - 2*z.1*z.2.1 + z.1^2*z.2.2
def lengthRatio (z : Param) := Real.sqrt (square z)
def phase (z : Param) := (z.1*z.2.2 - 2*z.2.1)/(lengthRatio z+1)

def amplitude (k : ℝ) (F : ℝ → ℂ) (z : Param) : ℂ :=
  Complex.I/4 * Complex.exp (Complex.I * k * (phase z : ℂ)) *
    F (z.1 / (k * lengthRatio z)) / (Real.sqrt (k * lengthRatio z) : ℂ)

theorem square_pos {z : Param} (hz : z ∈ box) : 0 < square z := by
  rcases hz with ⟨⟨hs,hu⟩,⟨_,hp⟩,hq,_⟩
  unfold square
  nlinarith [mul_nonneg (sq_nonneg z.1) hq,mul_le_mul_of_nonneg_left hp hs]

theorem regular {k : ℝ} (hk : 0 < k) {F : ℝ → ℂ} (hf : ContDiff ℝ ∞ F) :
    ContDiffOn ℝ 1 (amplitude k F) box := by
  intro z hz
  have ht := square_pos hz
  have hl : 0 < lengthRatio z := Real.sqrt_pos.2 ht
  have hd : ContDiffAt ℝ 1 lengthRatio z := by
    have hs : ContDiffAt ℝ 1 square z := by unfold square; fun_prop
    exact hs.sqrt ht.ne'
  have hp : ContDiffAt ℝ 1 phase z := by
    unfold phase
    exact ContDiffAt.div (by fun_prop) (hd.add contDiffAt_const) (by positivity)
  have hm : ContDiffAt ℝ 1 (fun w => k * lengthRatio w) z := contDiffAt_const.mul hd
  have hv := hm.sqrt (by exact (mul_pos hk hl).ne')
  have hr : ContDiffAt ℝ 1 (fun w : Param => w.1/(k*lengthRatio w)) z :=
    ContDiffAt.div (by fun_prop) hm (mul_pos hk hl).ne'
  have hf₁ : ContDiff ℝ 1 F := hf.of_le (by norm_num)
  have ha := hf₁.contDiffAt.comp z hr
  apply ContDiffAt.contDiffWithinAt
  unfold amplitude
  simp only [div_eq_mul_inv,← Complex.ofReal_inv]
  have hi : ContDiffAt ℝ 1 (fun w => ((Real.sqrt (k * lengthRatio w))⁻¹ : ℝ)) z :=
    hv.inv (Real.sqrt_pos.2 (mul_pos hk hl)).ne'
  have hh : ContDiffAt ℝ 1 (fun w => Complex.exp (Complex.I * k * (phase w : ℂ))) z := by
    have hphase : ContDiffAt ℝ 1 (fun w => (phase w : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z hp
    exact (contDiffAt_const.mul hphase).cexp
  simp only [Function.comp_def, div_eq_mul_inv] at ha
  exact ((contDiffAt_const.mul hh).mul ha).mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z hi)

theorem compact_bound {k : ℝ} (hk : 0 < k) {F : ℝ → ℂ} (hf : ContDiff ℝ ∞ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) (1/4), ∀ p ∈ Icc (-1:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1,
      ‖amplitude k F (s,p,q) - amplitude k F (0,p,q)‖ ≤ C*s := by
  have cv : Convex ℝ box := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have cp : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C,hC⟩ := (regular hk hf).exists_lipschitzOnWith one_ne_zero cv cp
  refine ⟨C,C.coe_nonneg,?_⟩
  intro s hs p hp q hq
  have h := hC.dist_le_mul (s,p,q) ⟨hs,hp,hq⟩
    (0,p,q) ⟨⟨le_rfl,by norm_num⟩,hp,hq⟩
  rw [dist_eq_norm,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg hs.1,
    max_eq_left hs.1] at h
  exact h

def coordinates (s : ℝ) (w y : Plane) : Param := (s,inner ℝ y w,‖y‖^2)

theorem mem_box {s : ℝ} (hs : s ∈ Icc (0:ℝ) (1/4)) {w y : Plane}
    (hw : ‖w‖ = 1) (hy : ‖y‖ ≤ 1) : coordinates s w y ∈ box := by
  have hp := abs_real_inner_le_norm y w
  rw [hw,mul_one] at hp
  exact ⟨hs,abs_le.mp (hp.trans hy),sq_nonneg _,
    show ‖y‖^2 ≤ 1 by nlinarith [norm_nonneg y]⟩

theorem ray {w y : Plane} (hw : ‖w‖ = 1) (hy : ‖y‖ ≤ 1)
    {r : ℝ} (hr : 4 ≤ r) :
    let z := coordinates r⁻¹ w y
    ‖y-r • w‖ = r * lengthRatio z ∧ ‖y-r • w‖-r = phase z ∧ 0 < lengthRatio z := by
  let z := coordinates r⁻¹ w y
  have h : 0 < r := by linarith
  have hz : z ∈ box := mem_box ⟨by positivity,by rw [inv_eq_one_div]; gcongr⟩ hw hy
  have sq := Real.sq_sqrt (square_pos hz).le
  have hl : 0 < lengthRatio z := Real.sqrt_pos.mpr (square_pos hz)
  have he : ‖y-r • w‖ = r * lengthRatio z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_pos h hl).le).mp
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hw,mul_one,Real.norm_eq_abs,
      sq_abs,mul_pow,lengthRatio,sq]
    simp only [square,z,coordinates]
    field_simp
    <;> ring
  refine ⟨he,?_,hl⟩
  change ‖y-r • w‖-r = (z.1*z.2.2 - 2*z.2.1)/(lengthRatio z+1)
  rw [he,eq_div_iff (by positivity : lengthRatio z+1 ≠ 0)]
  calc
    _ = r * (lengthRatio z ^ 2-1) := by ring
    _ = _ := by
      rw [lengthRatio,sq]
      simp only [square,z,coordinates]
      field_simp
      <;> ring

theorem free_identity {k : ℝ} (hk : 0 < k) {H : Radial.Profile} {F : ℝ → ℂ}
    (hp : HankelProfile 1 (H 0) F) {w y : Plane} (hw : ‖w‖ = 1) (hy : ‖y‖ ≤ 1)
    {r : ℝ} (hr : 4 ≤ r) :
    (Real.sqrt r : ℂ) * Complex.exp (-Complex.I * k * r) * freeKernel H k (r • w) y =
      amplitude k F (coordinates r⁻¹ w y) := by
  let z := coordinates r⁻¹ w y
  have h : 0 < r := by linarith
  obtain ⟨he,hp',hl⟩ := ray hw hy hr
  have hd : 0 < ‖y-r • w‖ := he.symm ▸ mul_pos h hl
  have ht : k*‖y-r • w‖ = r*(k*lengthRatio z) := by rw [he]; ring
  have hi : (k*‖y-r • w‖)⁻¹ = z.1/(k*lengthRatio z) := by
    rw [ht,mul_inv,div_eq_mul_inv]
    rfl
  have hx : Complex.exp (-Complex.I*k*r) *
      Complex.exp (Complex.I * ((1:ℝ):ℂ) * ((k*‖y-r • w‖:ℝ):ℂ)) =
      Complex.exp (Complex.I*k*(phase z:ℂ)) := by
    rw [← Complex.exp_add,show phase z = ‖y-r • w‖ - r from hp'.symm]
    congr 1
    push_cast
    ring
  have hs : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'
  change _ = amplitude k F z
  rw [freeKernel,hp.2 _ (mul_pos hk hd),hi,amplitude,← hx,
    show Real.sqrt (k*‖y-r • w‖) = Real.sqrt r * Real.sqrt (k*lengthRatio z)
      by rw [ht,Real.sqrt_mul h.le],Complex.ofReal_mul (Real.sqrt r) (Real.sqrt (k*lengthRatio z))]
  have hs₂ : (Real.sqrt (k*lengthRatio z) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hk hl)).ne'
  field_simp
  <;> ring

#print axioms compact_bound
#print axioms free_identity
end Helmholtz.HourD.Exterior
end
