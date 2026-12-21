import NextD1Experiment
import GeWKBHankel
import CnMeasuredIdentity
import CoHankelProfile


/-! §4.5. Compute the first two fixed-order Hankel jets from the smooth
profile, its outgoing normalization and the differential recurrences.
No large-argument estimate on the derivative is assumed. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open Helmholtz.Radial (Profile Relations nextD)
open Helmholtz.Direct.Comparison (OutgoingHankel)
open Helmholtz.Optimality.AngularParity (turn turn_add turn_zero turn_unit)
open Helmholtz.Optimality.AngularParity.Disk (hankelLead normalizedRadial)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Paper.WKB (TwoOrders hankelRoot hankelFirst wave_quarter)
namespace Helmholtz.Main.HankelJets

variable {F G : ℝ → ℂ} {H : Profile} {s t : ℝ}

def ray (F : ℝ → ℂ) (t : ℝ) := turn t * F t⁻¹ / (Real.sqrt t:ℂ)
def transport (F : ℝ → ℂ) (s : ℝ) : ℂ :=
  (Complex.I - (s:ℂ)/2)*F s - (s:ℂ)^2*deriv F s
def nextProfile (F : ℝ → ℂ) := -transport F

theorem turn_hasDeriv (t : ℝ) : HasDerivAt turn (turn t * Complex.I) t := by
  have he := ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const Complex.I).cexp
  simpa [turn,Complex.ofRealCLM_apply] using! he

private theorem derivative_algebra (u a b r y : ℂ) (hr : r ≠ 0) (he : r^2=y) :
    ((u*Complex.I*a + u*((-1/y^2)*b))*r - u*a*(1/(2*r))) / r^2 =
    u*((Complex.I-y⁻¹/2)*a-(y⁻¹)^2*b)/r := by
  subst y
  field_simp
  ring

theorem ray_deriv (hF : ContDiff ℝ ∞ F) (ht : 0 < t) :
    HasDerivAt (ray F) (ray (transport F) t) t := by
  have hf := (hF.differentiable (by simp) _).hasDerivAt.scomp t
    ((hasDerivAt_id' t).inv ht.ne')
  have hs := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).sqrt ht.ne')
  have hn : (Real.sqrt t:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have hq : (Real.sqrt t:ℂ)^2 = (t:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt ht.le]
  have h := ((turn_hasDeriv t).mul hf).div hs hn
  convert! h using 1 <;> try rfl
  simp only [ray,transport,Function.comp_apply,Pi.inv_apply,Complex.ofRealCLM_apply,
    Complex.real_smul,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_inv,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  exact (derivative_algebra _ _ _ _ _ hn hq).symm

theorem next_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (nextProfile F) := by
  have hd : ContDiff ℝ ∞ (deriv F) := ContDiff.deriv' (n:=∞) hF
  have hz := Complex.ofRealCLM.contDiff (n:=∞)
  unfold nextProfile transport
  exact (((contDiff_const.sub (hz.div_const _)).mul hF).sub ((hz.pow 2).mul hd)).neg

theorem first_ray (hp : HankelProfile 1 (H 0) F) (ht : 0 < t) :
    H 0 t = ray F t := by
  rw [hp.2 _ ht,ray,turn,Complex.ofReal_one,mul_one,mul_comm Complex.I (t:ℂ)]

theorem second_ray (hd : Relations H) (hp : HankelProfile 1 (H 0) F) (ht : 0 < t) :
    H 1 t = ray (nextProfile F) t := by
  have h : H 0 =ᶠ[𝓝 t] ray F := (eventually_gt_nhds ht).mono (fun _ h => first_ray hp h)
  have he := (hd.1 t ht).unique ((ray_deriv hp.1 ht).congr_of_eventuallyEq h)
  rw [show H 1 t = -ray (transport F) t by rw [← he,neg_neg]]
  simp [nextProfile,ray,neg_div]

theorem normalization (hfar : OutgoingHankel H) (hp : HankelProfile 1 (H 0) F) :
    F 0 = hankelLead := by
  have hlim : Tendsto (fun t : ℝ => F t⁻¹) atTop (𝓝 (F 0)) :=
    (hp.1.continuous.tendsto 0).comp tendsto_inv_atTop_zero
  have he : (fun t : ℝ => F t⁻¹) =ᶠ[atTop] normalizedRadial H := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hn : (Real.sqrt t:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
    have h₁ : turn (-t)*turn t = 1 := by rw [← turn_add,neg_add_cancel,turn_zero]
    rw [normalizedRadial,first_ray hp ht,ray,← mul_div_assoc,
      mul_assoc (Real.sqrt t:ℂ),← mul_assoc (turn (-t)),h₁,one_mul,
      mul_div_cancel_left₀ _ hn]
  exact tendsto_nhds_unique (hlim.congr' he) hfar

private theorem cancel_ray (ht : 0 < t) {u v w : ℂ}
    (he : turn t*u/(Real.sqrt t:ℂ) =
      turn t*v/(Real.sqrt t:ℂ) - ((t⁻¹:ℝ):ℂ)*(turn t*w/(Real.sqrt t:ℂ))) :
    u = v-((t⁻¹:ℝ):ℂ)*w := by
  have hn : (Real.sqrt t:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have hu : turn t ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hu
  apply (div_left_inj' hn).mp
  rw [he]
  ring

theorem transport_eq (hd : Relations H) (hp : HankelProfile 1 (H 0) F) (hs : 0 < s) :
    transport (nextProfile F) s = F s - (s:ℂ)*nextProfile F s := by
  let t := s⁻¹
  have ht : 0 < t := inv_pos.mpr hs
  have h : H 1 =ᶠ[𝓝 t] ray (nextProfile F) :=
    (eventually_gt_nhds ht).mono (fun _ hu => second_ray hd hp hu)
  have he := ((ray_deriv (next_smooth hp.1) ht).congr_of_eventuallyEq h).unique (hd.2 0 t ht)
  have h₁ : transport (nextProfile F) t⁻¹ =
      F t⁻¹ - ((t⁻¹:ℝ):ℂ)*nextProfile F t⁻¹ := by
    apply cancel_ray ht
    rw [nextD,first_ray hp ht,second_ray hd hp ht] at he
    simpa only [ray,Nat.zero_add,Nat.cast_one,one_div,Complex.real_smul,smul_eq_mul] using he
  simpa only [t,inv_inv] using h₁

private theorem cancel_quadratic (u v w y : ℂ) (hy : y ≠ 0)
    (h : (Complex.I-y/2)*(-((Complex.I-y/2)*u-y^2*v)) - y^2*w =
      u - y*(-((Complex.I-y/2)*u-y^2*v))) :
    w = u/4+(Complex.I+y/2)*v := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  linear_combination -h - u*Complex.I_sq

theorem profile_derivative (hd : Relations H) (hp : HankelProfile 1 (H 0) F) (hs : 0 < s) :
    deriv (nextProfile F) s = F s/4+(Complex.I+(s:ℂ)/2)*deriv F s := by
  exact cancel_quadratic _ _ _ _ (by exact_mod_cast hs.ne') (transport_eq hd hp hs)

theorem profile_boundary (hd : Relations H) (hp : HankelProfile 1 (H 0) F) :
    deriv (nextProfile F) 0 = F 0/4+Complex.I*deriv F 0 := by
  have h₁ : Continuous (deriv (nextProfile F)) :=
    (ContDiff.deriv' (n:=∞) (next_smooth hp.1)).continuous
  have h₂ : Continuous (fun s : ℝ => F s/4+(Complex.I+(s:ℂ)/2)*deriv F s) :=
    (hp.1.continuous.div_const _).add
      ((continuous_const.add (Complex.continuous_ofReal.div_const _)).mul
        (ContDiff.deriv' (n:=∞) hp.1).continuous)
  have he : deriv (nextProfile F) =ᶠ[𝓝[>] (0:ℝ)] fun s =>
      F s/4+(Complex.I+(s:ℂ)/2)*deriv F s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact profile_derivative hd hp hs
  have h := tendsto_nhds_unique
    (((h₁.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).congr' he)
    ((h₂.tendsto 0).mono_left nhdsWithin_le_nhds)
  simpa using h

theorem profile_initial (hf : ContDiff ℝ ∞ F) :
    deriv (nextProfile F) 0 = F 0/2-Complex.I*deriv F 0 := by
  have h : ContDiff ℝ ∞ (deriv F) := ContDiff.deriv' (n:=∞) hf
  have hz := Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))
  have he := (((((hz.div_const 2).const_sub Complex.I).mul
    (hf.differentiable (by simp) 0).hasDerivAt).sub
    ((hz.pow 2).mul (h.differentiable (by simp) 0).hasDerivAt)).neg).deriv
  have heq : nextProfile F =
      -((fun x => Complex.I - Complex.ofRealCLM x / 2)*F -
        (Complex.ofRealCLM : ℝ → ℂ)^2 * deriv F) := by
    funext s
    simp [nextProfile,transport]
  rw [heq,he]
  norm_num [Complex.ofRealCLM_apply,Pi.pow_apply] <;> ring

theorem jets (hd : Relations H) (hp : HankelProfile 1 (H 0) F) :
    deriv F 0 = -Complex.I/8*F 0 ∧
    nextProfile F 0 = -Complex.I*F 0 ∧ deriv (nextProfile F) 0 = 3/8*F 0 := by
  have he := (profile_initial hp.1).symm.trans (profile_boundary hd hp)
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination (-1/2:ℂ)*he + (F 0/8)*Complex.I_sq
  · simp [nextProfile,transport]
  rw [profile_initial hp.1]
  linear_combination (1/2:ℂ)*he

#print axioms jets
#print axioms normalization
end Helmholtz.Main.HankelJets
end



/-! The first two outgoing orders use one and the same large-t
threshold. The quadratic remainders come from Taylor's theorem on the
fixed interval [0,1] in the reciprocal variable. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open Helmholtz.Radial (Profile Relations nextD)
open Helmholtz.Direct.Comparison (OutgoingHankel)
open Helmholtz.Optimality.AngularParity (turn turn_add turn_zero turn_unit)
open Helmholtz.Optimality.AngularParity.Disk (hankelLead normalizedRadial)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Paper.WKB (TwoOrders hankelRoot hankelFirst wave_quarter)
namespace Helmholtz.Main.HankelJets

variable {F : ℝ → ℂ} {H : Profile} {t : ℝ}

theorem jet_bound (hf : ContDiff ℝ ∞ F) :
    ∃ C ≥ (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ‖F s - (F 0 + (s:ℂ)*deriv F 0)‖ ≤ C*s^2 := by
  have h₂ := contDiff_infty.mp hf (1+1)
  rw [Nat.cast_add,Nat.cast_one] at h₂
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (n:=1)
    (zero_le_one : (0:ℝ) ≤ 1) h₂.contDiffOn
  have h₁ : iteratedDerivWithin 1 F (Icc 0 1) 0 = deriv F 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        ((hf.of_le (by simp)).contDiffAt) (by simp),iteratedDeriv_one]
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro s hs
  have he := hC s hs
  rw [taylor_within_apply,Finset.sum_range_succ,Finset.sum_range_one,h₁,
    iteratedDerivWithin_zero] at he
  simp only [sub_zero,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,inv_one,pow_zero,
    pow_one,one_mul,one_smul,Complex.real_smul,smul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

def firstRay (F : ℝ → ℂ) (t : ℝ) :=
  turn t * (F 0 + ((t⁻¹:ℝ):ℂ)*deriv F 0) / (Real.sqrt t:ℂ)

theorem root_eq (t : ℝ) :
    hankelRoot t = Real.sqrt (2/π)/Real.sqrt t := by
  rw [hankelRoot,← div_div,Real.sqrt_div (by positivity)]

theorem phase_minus : turn (-(π/2)) = -Complex.I := by
  have h : turn (π/2) = Complex.I := wave_quarter
  have he : turn (-(π/2)) * Complex.I = 1 := by
    rw [← h,← turn_add,neg_add_cancel,turn_zero]
  apply mul_right_cancel₀ Complex.I_ne_zero
  rw [he,neg_mul,← sq,Complex.I_sq,neg_neg]

theorem order_zero (h₀ : F 0 = hankelLead) (h₁ : deriv F 0 = -Complex.I/8*F 0) (t : ℝ) :
    hankelFirst 0 t = firstRay F t := by
  change (hankelRoot t:ℂ)*turn (t - ((0:ℕ):ℝ)*π/2 - π/4) * _ = _
  have h : turn (t - ((0:ℕ):ℝ)*π/2 - π/4) = turn t * turn (-(π/4)) := by
    rw [← turn_add]
    congr 1
    norm_num [sub_eq_add_neg]
  rw [h,root_eq,firstRay,h₁,h₀,hankelLead]
  push_cast
  ring

theorem order_one (h₀ : F 0 = hankelLead) (h₁ : nextProfile F 0 = -Complex.I*F 0)
    (h₂ : deriv (nextProfile F) 0 = 3/8*F 0) (t : ℝ) :
    hankelFirst 1 t = firstRay (nextProfile F) t := by
  change (hankelRoot t:ℂ)*turn (t - ((1:ℕ):ℝ)*π/2 - π/4) * _ = _
  have h : turn (t - ((1:ℕ):ℝ)*π/2 - π/4) =
      turn t * (-Complex.I) * turn (-(π/4)) := by
    rw [← phase_minus,← turn_add,← turn_add]
    congr 1
    norm_num [sub_eq_add_neg]
  rw [h,root_eq,firstRay,h₁,h₂,h₀,hankelLead]
  push_cast
  linear_combination
    -(3 * (Real.sqrt (2/π):ℂ) * turn t * turn (-(π/4)) /
      (8 * (t:ℂ) * (Real.sqrt t:ℂ))) * Complex.I_sq

theorem ray_error (hf : ContDiff ℝ ∞ F) :
    ∃ C ≥ (0:ℝ), ∀ t ≥ (1:ℝ), ‖ray F t - firstRay F t‖ ≤ C*hankelRoot t/t^2 := by
  obtain ⟨C,hC,h⟩ := jet_bound hf
  have hp : 0 < Real.sqrt (2/π) := by positivity
  refine ⟨C/Real.sqrt (2/π),by positivity,?_⟩
  intro t ht
  have ht' := one_pos.trans_le ht
  have hi : t⁻¹ ∈ Icc (0:ℝ) 1 := ⟨by positivity,inv_le_one_of_one_le₀ ht⟩
  rw [ray,firstRay,← sub_div,← mul_sub,norm_div,norm_mul,turn_unit,one_mul,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),root_eq]
  exact (div_le_div_of_nonneg_right (h _ hi) (Real.sqrt_nonneg _)).trans_eq
    (by field_simp)

theorem two_orders (hd : Relations H) (hfar : OutgoingHankel H)
    (hp : HankelProfile 1 (H 0) F) : TwoOrders H := by
  obtain ⟨A,hA,h₁⟩ := ray_error hp.1
  obtain ⟨B,hB,h₂⟩ := ray_error (next_smooth hp.1)
  obtain ⟨d₀,p₁,d₁⟩ := jets hd hp
  have h₀ := normalization hfar hp
  refine ⟨hd.1,max A B,1,hA.trans (le_max_left _ _),one_pos,?_⟩
  intro ν hν t ht
  have hm {C : ℝ} (hC : C ≤ max A B) :
      C*hankelRoot t/t^2 ≤ max A B*hankelRoot t/t^2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
      (sq_nonneg _)
  have ht' := one_pos.trans_le ht
  rcases (show ν = 0 ∨ ν = 1 by omega) with rfl | rfl
  · rw [first_ray hp ht',order_zero h₀ d₀]
    exact (h₁ t ht).trans (hm (le_max_left _ _))
  rw [second_ray hd hp ht',order_one h₀ p₁ d₁]
  exact (h₂ t ht).trans (hm (le_max_right _ _))

open Helmholtz.Nontrapping.ShellGain.Arc (Analytical)
open Helmholtz.HourD (ClassicalFacts)

theorem orders_from_physics (h : ClassicalFacts H) (a : Analytical H) : TwoOrders H := by
  obtain ⟨_,hp⟩ := a.asymptotic
  exact two_orders h.relations h.hankel hp

#print axioms two_orders
#print axioms orders_from_physics
end Helmholtz.Main.HankelJets
end


