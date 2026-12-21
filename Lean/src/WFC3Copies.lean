import Helmholtz.Data
import Helmholtz.Signs

/-! TeX 2227–2245. Signed smooth copies under (x,y) ↦ (x+L,-y).
The signs are the very same word as in the ordered cancellation theorem.
All supports lie in a compact region separated from y=0. -/
noncomputable section
open Set Helmholtz.Data Helmholtz2D.Signs
open scoped ContDiff
namespace Helmholtz.Instability.Strip

def spacing (R : ℕ) := (1:ℝ)/(8*(2:ℝ)^R)
def radius (R : ℕ) (W : ℝ) := min (spacing R) W / 64
def windowBump : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def lensPatch (R : ℕ) (W : ℝ) (i : ℕ) (z : Plane) :=
  windowBump ((z 0 - i * spacing R) / radius R W) *
  windowBump (((-1:ℝ)^i * z 1 - W/8) / radius R W)

def signedCopies (R : ℕ) (W : ℝ) (z : Plane) :=
  ∑ i ∈ Finset.range (2^R), (((word R)[i]?.getD 0 : ℤ) : ℝ) * lensPatch R W i z

theorem spacing_pos (R : ℕ) : 0 < spacing R := by unfold spacing; positivity

theorem spacing_bound (R : ℕ) : (2:ℝ)^R * spacing R = 1/8 ∧ spacing R ≤ 1/8 := by
  have he : (2:ℝ)^R * spacing R = 1/8 := by unfold spacing;field_simp
  exact ⟨he,(le_mul_of_one_le_left (spacing_pos R).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans_eq he⟩

theorem radius_pos (R : ℕ) {W : ℝ} (hw : 0 < W) : 0 < radius R W :=
  div_pos (lt_min (spacing_pos R) hw) (by norm_num)

theorem smooth_copies (R : ℕ) (W : ℝ) : ContDiff ℝ ∞ (signedCopies R W) := by
  unfold signedCopies
  apply ContDiff.sum
  intro i _
  have h₀ : ContDiff ℝ ∞ (fun z : Plane => z 0) :=
    (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contDiff
  have h₁ : ContDiff ℝ ∞ (fun z : Plane => z 1) :=
    (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff
  have hx : ContDiff ℝ ∞ (fun z : Plane => (z 0 - i * spacing R) / radius R W) :=
    (h₀.sub contDiff_const).div_const _
  have hy : ContDiff ℝ ∞ (fun z : Plane => ((-1:ℝ)^i * z 1 - W/8) / radius R W) :=
    ((contDiff_const.mul h₁).sub contDiff_const).div_const _
  exact contDiff_const.mul ((windowBump.contDiff.comp hx).mul (windowBump.contDiff.comp hy))

theorem patch_bounds {R i : ℕ} {W : ℝ} (hw : 0 < W) {z : Plane}
    (hz : lensPatch R W i z ≠ 0) :
    |z 0 - i * spacing R| ≤ spacing R / 64 ∧ W/16 ≤ |z 1| ∧ |z 1| ≤ W/4 := by
  have aux (x : ℝ) (h : windowBump (x / radius R W) ≠ 0) : |x| ≤ radius R W := by
    have hs : x / radius R W ∈ Function.support windowBump := h
    rw [windowBump.support_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,
      abs_div,abs_of_pos (radius_pos R hw)] at hs
    change |x| / radius R W < 1 at hs
    exact (div_lt_one (radius_pos R hw)).mp hs |>.le
  have hx := aux (z 0 - i * spacing R) (left_ne_zero_of_mul hz)
  have hy := aux ((-1:ℝ)^i * z 1 - W/8) (right_ne_zero_of_mul hz)
  have hr : radius R W ≤ W/64 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨hx.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)),?_⟩
  obtain ⟨hl,hu⟩ := abs_le.mp (hy.trans hr)
  have he : |z 1| = (-1:ℝ)^i * z 1 := by
    have hh : |(-1:ℝ)^i * z 1| = |z 1| := by simp [abs_mul,abs_pow]
    exact hh.symm.trans (abs_of_nonneg (by linarith))
  rw [he]
  constructor <;> linarith

theorem patches_disjoint {R i j : ℕ} {W : ℝ} (hw : 0 < W) (hij : i < j)
    {z : Plane} (hi : lensPatch R W i z ≠ 0) : lensPatch R W j z = 0 := by
  by_contra hj
  have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  have hl := mul_le_mul_of_nonneg_right hh (spacing_pos R).le
  linarith [(abs_le.mp (patch_bounds hw hi).1).2,
    (abs_le.mp (patch_bounds hw hj).1).1,spacing_pos R]

theorem copies_region (R : ℕ) {W : ℝ} (hw : 0 < W) {z : Plane}
    (hz : z ∈ tsupport (signedCopies R W)) :
    |z 0| ≤ 1/5 ∧ W/16 ≤ |z 1| ∧ |z 1| ≤ W/4 := by
  let S : Set Plane := {x | |x 0| ≤ 1/5 ∧ W/16 ≤ |x 1| ∧ |x 1| ≤ W/4}
  have c₀ : Continuous (fun x : Plane => |x 0|) :=
    ((EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).continuous).abs
  have c₁ : Continuous (fun x : Plane => |x 1|) :=
    ((EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous).abs
  have cs : IsClosed S := (isClosed_le c₀ continuous_const).inter
    ((isClosed_le continuous_const c₁).inter (isClosed_le c₁ continuous_const))
  refine closure_minimal ?_ cs hz
  intro x hx
  by_contra hs
  apply hx
  unfold signedCopies
  apply Finset.sum_eq_zero
  intro i hi
  suffices lensPatch R W i x = 0 by rw [this,mul_zero]
  by_contra he
  obtain ⟨ha,hb⟩ := patch_bounds hw he
  have hn : (i:ℝ) ≤ (2:ℝ)^R := by exact_mod_cast (Finset.mem_range.mp hi).le
  have hp := mul_le_mul_of_nonneg_right hn (spacing_pos R).le
  have hq := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (spacing_pos R).le
  apply hs
  refine ⟨abs_le.mpr ?_,hb⟩
  obtain ⟨hu,hv⟩ := abs_le.mp ha
  constructor <;> linarith [(spacing_bound R).1,(spacing_bound R).2]

theorem copies_support (R : ℕ) {W : ℝ} (hw : 0 < W) (hu : W ≤ 1/8) :
    tsupport (signedCopies R W) ⊆ Metric.ball 0 (1/2 : ℝ) := by
  intro z hz
  obtain ⟨hx,_,hy⟩ := copies_region R hw hz
  have h₁ : |z 1| ≤ 1/32 := by linarith
  rw [Metric.mem_ball,dist_zero_right]
  have hs : ‖z‖^2 ≤ (1/5:ℝ)^2 + (1/32:ℝ)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx 2) (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)
  nlinarith

theorem first_sign (R : ℕ) : (word R)[0]? = some 1 := by
  induction R with
  | zero => rfl
  | succ r ih =>
    rw [word,List.getElem?_append_left (by rw [word_length];positivity)]
    exact ih

theorem copies_nonzero (R : ℕ) {W : ℝ} (hw : 0 < W) :
    signedCopies R W !₂[0,W/8] = 1 := by
  let z : Plane := !₂[0,W/8]
  have h₀ : windowBump 0 = 1 := windowBump.one_of_mem_closedBall
    (Metric.mem_closedBall_self windowBump.rIn_pos.le)
  have hh : lensPatch R W 0 z = 1 := by
    change windowBump ((0 - (↑(0:ℕ):ℝ)*spacing R) / radius R W) *
      windowBump (((-1:ℝ)^0 * (W/8) - W/8) / radius R W) = 1
    simp [h₀]
  change signedCopies R W z = 1
  rw [signedCopies,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by positivity))]
  · simp [hh,first_sign]
  intro i _ hi
  rw [patches_disjoint hw (Nat.pos_of_ne_zero hi) (by rw [hh];norm_num),mul_zero]

#print axioms spacing_pos
#print axioms spacing_bound
#print axioms radius_pos
#print axioms smooth_copies
#print axioms patch_bounds
#print axioms patches_disjoint
#print axioms copies_region
#print axioms copies_support
#print axioms first_sign
#print axioms copies_nonzero
end Helmholtz.Instability.Strip
end
