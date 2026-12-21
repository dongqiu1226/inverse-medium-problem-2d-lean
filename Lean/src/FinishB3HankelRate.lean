import FinishB3HankelLaw

/-! Positive-axis rates from the two terms of the undifferentiated
Hankel expansion. All inequalities used after this point are real
one-dimensional estimates for orders zero and one. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell.Orders
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift (wave wave_norm wave_add)
open Filter Set
open scoped Real ContDiff Topology
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

def Rate (j : ℕ) (f : ℝ → ℂ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t : ℝ in atTop, ‖f t‖ ≤ A/(Real.sqrt t*t^j)

variable {H : Profile} {j i : ℕ} {f g : ℝ → ℂ} {t : ℝ}

theorem Rate.transfer (h : Rate j f) (he : ∀ t : ℝ, 0 < t → g t = f t) : Rate j g := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,eventually_gt_atTop 0] with t ht hp
  rw [he t hp]
  exact ht

theorem Rate.add (h : Rate j f) (q : Rate j g) : Rate j (fun t => f t + g t) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := q
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with t ht ht'
  rw [add_div]
  exact (norm_add_le _ _).trans (add_le_add ht ht')

theorem Rate.sub (h : Rate j f) (q : Rate j g) : Rate j (fun t => f t - g t) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := q
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with t ht ht'
  rw [add_div]
  exact (norm_sub_le _ _).trans (add_le_add ht ht')

theorem Rate.scale (h : Rate j f) (c : ℂ) : Rate j (fun t => c*f t) := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨‖c‖*A,by positivity,?_⟩
  filter_upwards [ha] with t ht
  rw [norm_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem Rate.lower (h : Rate j f) (hij : i ≤ j) : Rate i f := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,eventually_ge_atTop 1] with t ht hp
  have ht' := zero_lt_one.trans_le hp
  exact ht.trans (div_le_div_of_nonneg_left hA (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hij) (Real.sqrt_nonneg _)))

theorem Rate.weight (h : Rate j f) (i : ℕ) : Rate (j+i) (fun t => u t ^ i*f t) := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,eventually_gt_atTop 0] with t ht hp
  rw [norm_mul,norm_pow,u,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  simp only [pow_add,div_eq_mul_inv,mul_inv,inv_pow]
  ring

def root (t : ℝ) := (hankelRoot t : ℂ)

theorem root_eq (ht : 0 < t) : hankelRoot t = Real.sqrt (2/π)/Real.sqrt t := by
  rw [hankelRoot,div_mul_eq_div_div,Real.sqrt_div (by positivity)]

theorem root_rate : Rate 0 root := by
  refine ⟨Real.sqrt (2/π),Real.sqrt_nonneg _,?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [root,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ hankelRoot t from Real.sqrt_nonneg _),
    root_eq ht,pow_zero,mul_one]

theorem phases (t : ℝ) :
    PhaseLift.wave (π/4-t)*PhaseLift.wave (t-π/4) = 1 ∧
    PhaseLift.wave (π/4-t)*PhaseLift.wave (t-π/2-π/4) = -Complex.I := by
  constructor
  · rw [← wave_add,show π/4-t+(t-π/4) = 0 by ring]
    simp [PhaseLift.wave]
  apply mul_right_cancel₀ Complex.I_ne_zero
  rw [neg_mul,Complex.I_mul_I,neg_neg,← wave_quarter,← wave_add,← wave_add,
    show π/4-t+(t-π/2-π/4)+π/2 = 0 by ring]
  simp [PhaseLift.wave]

def e₀ (H : Profile) (t : ℝ) :=
  X H 0 t - root t * (1-Complex.I*u t/8)
def e₁ (H : Profile) (t : ℝ) :=
  Y H 0 t - root t * (-Complex.I+3*u t/8)

theorem two_errors (h : TwoOrders H) : Rate 2 (e₀ H) ∧ Rate 2 (e₁ H) := by
  have he (ν : ℕ) (hn : ν ≤ 1) : Rate 2
      (fun t => raw H ν t - PhaseLift.wave (π/4-t)*hankelFirst ν t) := by
    obtain ⟨C,T,hC,hT,hh⟩ := h.2
    refine ⟨C*Real.sqrt (2/π),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [show raw H ν t = PhaseLift.wave (π/4-t) * H ν t from rfl,← mul_sub,norm_mul,wave_norm,one_mul]
    refine (hh ν hn t ht).trans_eq ?_
    rw [root_eq (hT.trans_le ht),← mul_div_assoc,← div_mul_eq_div_div]
  have factor (W a w b : ℂ) : W*(a*w*b) = a*(W*w)*b := by ring
  constructor
  · apply (he 0 (by decide)).transfer
    intro t ht
    simp only [e₀,X,iteratedDeriv_zero,hankelFirst,root,u]
    congr 1
    simp only [Nat.cast_zero,zero_mul,zero_div,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    rw [factor (PhaseLift.wave _),(phases t).1]
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    <;> ring
  apply (he 1 le_rfl).transfer
  intro t ht
  simp only [e₁,Y,iteratedDeriv_zero,hankelFirst,root,u,Nat.cast_one,one_mul,one_pow,mul_one]
  congr 1
  rw [factor (PhaseLift.wave _),(phases t).2]
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp
  <;> ring_nf
  <;> simp only [Complex.I_sq]
  <;> ring

end Helmholtz.Simple.Upper.Defect.Shell.Orders
end
