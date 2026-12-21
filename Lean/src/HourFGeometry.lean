import NextC

/-! Section 6.2. Work in the common open strip |x| < 1/8. Every
relative patch displacement has modulus at most 1/8 − L. Thus even
at the two extreme patches the translated strip is inside the plateau.
The incoming section lies half a spacing from the end of this strip. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

abbrev east := chart (axis 0)
abbrev north := chart (axis 1)
abbrev orient (rev : Bool) : ℝ := if rev then -1 else 1
abbrev entrance (r : ℕ) (rev : Bool) := orient rev * (spacing r / 2 - 1/8)
abbrev height {r p : ℕ} (h : LensData r p) := width h.w p / 2
abbrev medium {r p : ℕ} (h : LensData r p) := diskModel h.model
abbrev tube {r p : ℕ} (h : LensData r p) (z : ℂ) :=
  InStrip east north z (-(1/8)) (1/8) (height h)
abbrev plateau {r p : ℕ} (h : LensData r p) (z : ℂ) :=
  InStrip east north z (-(1/4)) (1/4) (height h)

theorem east_eq (z : ℂ) : inner ℝ east z = z.re := disk_axis z
theorem north_eq (z : ℂ) : inner ℝ north z = z.im := by
  rw [north,disk_inner,axis_coord]; rfl

theorem orient_abs (rev : Bool) : |orient rev| = 1 := by cases rev <;> simp [orient]

theorem entrance_in (r : ℕ) (rev : Bool) : entrance r rev ∈ Ioo (-(1/8)) (1/8) := by
  cases rev <;> simp only [entrance,orient,Bool.false_eq_true,if_false,if_true,
    neg_one_mul,one_mul,mem_Ioo] <;> constructor <;>
      linarith [spacing_pos r,(spacing_bound r).2]

variable {r p i j a b : ℕ} (h : LensData r p)

theorem span (hi : i < 2^r) : (i : ℝ)*spacing r ≤ 1/8-spacing r := by
  have h' : (i:ℝ)+1 ≤ (2:ℝ)^r := by exact_mod_cast Nat.succ_le_of_lt hi
  linarith [mul_le_mul_of_nonneg_right h' (spacing_pos r).le,(spacing_bound r).1]

theorem copies_margin {z : ℂ} (hz : z ∈ tsupport (medium h).χ) :
    |z.re| ≤ 1/8 - spacing r / 2 := by
  refine closure_minimal (s:=Function.support (medium h).χ) ?_
    (isClosed_le (show Continuous (fun x : ℂ => |x.re|) by fun_prop) continuous_const) hz
  intro x hx
  change |x.re| ≤ 1/8-spacing r/2
  by_contra he
  apply hx
  change signedCopies r h.W (chart.symm x) = 0
  unfold signedCopies
  apply Finset.sum_eq_zero
  intro m hm
  suffices lensPatch r h.W m (chart.symm x) = 0 by rw [this,mul_zero]
  by_contra hn
  have hb : |x.re - m*spacing r| ≤ spacing r / 64 := (patch_bounds h.W_pos hn).1
  have hh := span (Finset.mem_range.mp hm)
  have hl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (spacing_pos r).le
  apply he
  rw [abs_le] at hb ⊢
  constructor <;> linarith [spacing_pos r,(spacing_bound r).2]

theorem tube_plateau {z : ℂ} (hz : tube h z) : plateau h z := by
  exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩

theorem compact_axis {z : ℂ} (hz : plateau h z) : ‖z‖ ≤ 1/2 := by
  rw [plateau,InStrip,east_eq,north_eq,mem_Ioo,abs_lt] at hz
  have hw : height h ≤ 1/16 := by
    unfold height
    linarith [(width_bounds h.positive p).2,h.upper]
  have hi : |z.im| ≤ 1/16 := abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hr : |z.re| ≤ 1/4 := abs_le.mpr ⟨hz.1.1.le,hz.1.2.le⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

theorem narrow {c : ℝ} (hs : (medium h).Channel east north (-(1/4)) (1/4) (height h) c) :
    (medium h).Channel east north (-(1/8)) (1/8) (height h) c := by
  refine ⟨hs.unit,hs.aperture,hs.small,fun z hz => hs.flat z (tube_plateau h hz),?_,?_⟩
  · intro z hz
    exact hs.edge z ⟨by linarith [hz.1],by linarith [hz.2]⟩
  intro z hz
  refine ⟨?_,(hs.patches z hz).2⟩
  rw [east_eq]
  have hh := abs_le.mp (copies_margin h hz)
  constructor <;> linarith [spacing_pos r,hh.1,hh.2]

theorem after_entry (hi : i < 2^r) (rev : Bool) {z : ℂ}
    (hz : z ∈ tsupport (disk_pieces h i).χ) :
    orient rev * entrance r rev < orient rev * inner ℝ east z := by
  have h₀ := abs_le.mp (piece_bounds r h.W chart (medium h) h.W_pos rfl disk_axis i hz)
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (spacing_pos r).le
  unfold east
  cases rev <;> simp only [entrance,orient,Bool.false_eq_true,if_true,if_false,one_mul,neg_one_mul] <;>
    linarith [h₀.1,h₀.2,span hi,spacing_pos r,(spacing_bound r).2]

def shift (r j b : ℕ) := (move (spacing r))^[j] ∘ (back (spacing r))^[b]
def jump (r j b : ℕ) : ℝ := (j:ℝ)*spacing r - b*spacing r

theorem shift_re (r j b : ℕ) (z : ℂ) : (shift r j b z).re = z.re + jump r j b := by
  have hi := move_re b (spacing r) ((back (spacing r))^[b] z)
  rw [(show Function.LeftInverse (move (spacing r)) (back (spacing r)) from
    move_inverse _).iterate b] at hi
  rw [shift,Function.comp_apply,move_re,jump]
  linarith

theorem shift_im (r j b : ℕ) (z : ℂ) :
    (shift r j b z).im = ((-1:ℝ)^j * (-1)^b) * z.im := by
  have hi := move_im b (spacing r) ((back (spacing r))^[b] z)
  rw [(show Function.LeftInverse (move (spacing r)) (back (spacing r)) from
    move_inverse _).iterate b] at hi
  rw [shift,Function.comp_apply,move_im]
  conv_rhs => rw [hi]
  rw [mul_assoc,← mul_assoc ((-1:ℝ)^b),← mul_pow]
  simp

theorem shift_height (r j b : ℕ) (z : ℂ) : |(shift r j b z).im| = |z.im| := by
  rw [shift_im,abs_mul,abs_mul,abs_pow,abs_pow]; simp

theorem shift_cancel' (r j b : ℕ) (z : ℂ) : shift r b j (shift r j b z) = z := by
  simp only [shift,Function.comp_apply,
    (show Function.LeftInverse (back (spacing r)) (move (spacing r)) from inverse_move _).iterate j _,
    (show Function.LeftInverse (move (spacing r)) (back (spacing r)) from move_inverse _).iterate b _]

theorem jump_le (hj : j < 2^r) (hb : b < 2^r) : |jump r j b| ≤ 1/8-spacing r := by
  rw [jump,abs_le]
  have hn (m : ℕ) := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (spacing_pos r).le
  constructor <;> linarith [hn j,hn b,span hj,span hb]

theorem shift_plateau (hj : j < 2^r) (hb : b < 2^r) {z : ℂ} (hz : tube h z) :
    plateau h (shift r j b z) := by
  rw [tube,InStrip,east_eq,north_eq] at hz
  rw [plateau,InStrip,east_eq,north_eq,shift_re,shift_height]
  have hd := abs_le.mp (jump_le hj hb)
  refine ⟨?_,hz.2⟩
  constructor <;> linarith [spacing_pos r,hz.1.1,hz.1.2,hd.1,hd.2]

theorem profile_disk {z : ℂ} (hz : plateau h z) :
    1 + (medium h).r z = (Real.cosh (frequency r * z.im))⁻¹^2 := by
  rw [plateau,InStrip,east_eq,north_eq] at hz
  have hm : InStrip (axis 0) (axis 1) (chart.symm z) (-(1/4)) (1/4) (width h.w p) := by
    rw [InStrip,axis_coord,axis_coord]
    refine ⟨hz.1,?_⟩
    change |z.im| < width h.w p
    unfold height at hz
    linarith [hz.2,(width_bounds h.positive p).1]
  have hc := h.full_chart.profile _ hm
  rw [axis_coord,one_div,← inv_pow] at hc
  exact hc

theorem shift_medium (hj : j < 2^r) (hb : b < 2^r) {z : ℂ} (hz : tube h z) :
    (medium h).r (shift r j b z) = (medium h).r z := by
  apply add_left_cancel (a:=(1:ℝ))
  rw [profile_disk h (shift_plateau h hj hb hz),profile_disk h (tube_plateau h hz)]
  have he : Real.cosh (frequency r * (shift r j b z).im) = Real.cosh (frequency r * z.im) := by
    apply le_antisymm <;> rw [Real.cosh_le_cosh,abs_mul,abs_mul,shift_height]
  rw [he]

theorem section_before (hi : i < 2^r) (ha : a < 2^r) (he : i+b = a+j)
    (rev : Bool) {z y : ℂ} (hz : inner ℝ east z = entrance r rev)
    (hy : y ∈ tsupport (disk_pieces h i).χ) :
    orient rev * inner ℝ east (shift r j b z) < orient rev * inner ℝ east y := by
  have hd : jump r j b = (i:ℝ)*spacing r - a*spacing r := by
    have hn : (i:ℝ)+b = a+(j:ℝ) := by exact_mod_cast he
    unfold jump
    have hm : ((i:ℝ)+b)*spacing r = (a+(j:ℝ))*spacing r := congrArg (fun x : ℝ => x * spacing r) hn
    linarith
  have h₀ := abs_le.mp (piece_bounds r h.W chart (medium h) h.W_pos rfl disk_axis i hy)
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (spacing_pos r).le
  rw [east_eq,shift_re,← east_eq z,hz,hd]
  unfold east
  cases rev <;> simp only [entrance,orient,Bool.false_eq_true,if_true,if_false,one_mul,neg_one_mul] <;>
    linarith [h₀.1,h₀.2,span ha,spacing_pos r,(spacing_bound r).2]

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
