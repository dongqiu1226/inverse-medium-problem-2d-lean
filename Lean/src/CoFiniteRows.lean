import CoPhysicalAngle
import CoTimeDiagonal
import CoRowPatches

/- Lemma 4.5, lines 1055–1059. Finite phase partitions and a
complementary kernel. No bound on the total angular row is supplied.
The complement uses the same spectral identity as the patch terms. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

def gram (r s : CircleL2) : ℂ := inner ℂ r s / ((2*Real.pi:ℝ):ℂ)

theorem gram_diag {r : CircleL2} {h : ℝ} {S : ℂ}
    (hid : gram r r = ((4*Real.pi*h^2:ℝ):ℂ)*S) :
    ((‖r‖^2:ℝ):ℂ) = ((8*Real.pi^2*h^2:ℝ):ℂ)*S := by
  have hp := Real.pi_pos
  have hz : ((2*Real.pi:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hi : inner ℂ r r = ((‖r‖^2:ℝ):ℂ) := by
    simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) r
  rw [gram,hi,div_eq_iff hz] at hid
  rw [hid]
  push_cast
  ring

theorem complement_bound {r : CircleL2} {h F : ℝ} {S : ℂ}
    (hh : 0 < h) (hh' : h ≤ 1) (hb : ‖S‖ ≤ F)
    (hid : gram r r = ((4*Real.pi*h^2:ℝ):ℂ)*S) :
    ‖r‖ ≤ Real.sqrt (8*Real.pi^2*F) := by
  have hp := Real.pi_pos
  have hf := (norm_nonneg _).trans hb
  apply Real.le_sqrt_of_sq_le
  have ha := congrArg norm (gram_diag hid)
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity : 0 < 8*Real.pi^2*h^2)] at ha
  rw [ha,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (by nlinarith : h^2 ≤ 1)).trans hb)
    (by positivity)

theorem finite_recovery {α : Type*} {I : Finset α} {w c : CircleL2} {f : α → CircleL2}
    {A B d m : ℝ} (hd : 0 < d) (hm : d ≤ m)
    (hp : ∀ i ∈ I, ‖f i‖^2 ≤ A) (hc : ‖c‖ ≤ B)
    (h : Real.sqrt m • w = (∑ i ∈ I, f i)+c) :
    ‖w‖ ≤ ((I.card:ℝ) * Real.sqrt A + B) / Real.sqrt d := by
  have hb : ‖∑ i ∈ I, f i‖ ≤ (I.card:ℝ) * Real.sqrt A := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ I, Real.sqrt A := Finset.sum_le_sum fun i hi =>
        Real.le_sqrt_of_sq_le (hp i hi)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have ht := (norm_add_le (∑ i ∈ I, f i) c).trans (add_le_add hb hc)
  rw [← h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hd),mul_comm]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm) (norm_nonneg _)).trans ht

def rowConst (n : ℕ) (C D F d : ℝ) :=
  ((n:ℝ)*Real.sqrt (smoothCap C D F) + Real.sqrt (8*Real.pi^2*F)) / Real.sqrt d

theorem rowConst_nonneg (n : ℕ) (C D F d : ℝ) : 0 ≤ rowConst n C D F d := by
  unfold rowConst
  positivity

theorem smooth_row {α : Type*} {I : Finset α} {w c : CircleL2} {f : α → CircleL2}
    {d m h E T C D F τ : ℝ} {ω : ℝ → ℝ}
    {W : α → ℝ → ℂ} {S R : α → ℂ} {S₀ : ℂ}
    (hd : 0 < d) (hm : d ≤ m) (hh : 0 < h) (hh' : h ≤ 1) (ht : 0 ≤ T)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hω : ∀ t ∈ Icc (-T) T, |ω t| ≤ D)
    (hint : ∀ i ∈ I, IntervalIntegrable
      (fun t => timeWeight h E ω t * W i t) volume (-T) T)
    (hadj : ∀ i ∈ I, ∀ t, W i (-t) = conj (W i t))
    (hshort : ∀ i ∈ I, ∀ t : ℝ, |t| ≤ τ →
      ‖W i t * W i (-t)‖ ≤ C^2 * ((h⁻¹)^4 * ((1+|t|/h)^4)⁻¹))
    (hlong : ∀ i ∈ I, ∀ t ∈ Icc (-T) T, τ ≤ |t| → ‖W i t‖ ≤ C/(1+T)^2)
    (hstone : ∀ i ∈ I, S i =
      kernelTimeIntegral h E T ω (W i) / ((2*Real.pi*h:ℝ):ℂ) + R i)
    (hR : ∀ i ∈ I, ‖R i‖ ≤ F)
    (hj : ∀ i ∈ I, gram (f i) (f i) = ((4*Real.pi*h^2:ℝ):ℂ)*S i)
    (hc : gram c c = ((4*Real.pi*h^2:ℝ):ℂ)*S₀) (hb : ‖S₀‖ ≤ F)
    (h : Real.sqrt m • w = (∑ i ∈ I, f i)+c) :
    ‖w‖ ≤ rowConst I.card C D F d := by
  refine finite_recovery hd hm ?_ (complement_bound hh hh' hb hc) h
  intro i hi
  exact localized_mass hh hh' ht hC hD hF (sq_nonneg _) (hint i hi)
    hω (hadj i hi) (hshort i hi) (hlong i hi) (hstone i hi) (hR i hi)
    (gram_diag (hj i hi))

#print axioms gram_diag
#print axioms complement_bound
#print axioms finite_recovery
#print axioms rowConst_nonneg
#print axioms smooth_row
end Helmholtz.Paper.SmoothRows
end
