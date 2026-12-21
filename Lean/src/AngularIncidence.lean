import AngularParity

/-!
# Angular incidence on the support disk

Class C, Lemma 5.8. Encode the point (x₁,x₂) by p=x₁−i x₂. The
angular integral uses unnormalized arc length on the unit circle and
the fixed density exp(i j θ). In particular the factor 2π is retained.
Integration of the angular derivative gives a recurrence, with no
special-function theorem or high-order Hankel asymptotics required.
-/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace Helmholtz.Optimality.AngularParity

def turn (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

theorem turn_add (s t : ℝ) : turn (s+t) = turn s * turn t := by
  rw [turn,turn,turn,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_unit (t : ℝ) : ‖turn t‖ = 1 := by
  simp [turn,Complex.norm_exp,Complex.mul_re]

theorem turn_formula (t : ℝ) :
    turn t = (Real.cos t : ℂ) + (Real.sin t : ℂ)*Complex.I := by
  simp only [turn,Complex.exp_mul_I,Complex.ofReal_sin,Complex.ofReal_cos]

theorem turn_period (j : ℤ) : turn ((j:ℝ)*(2*Real.pi)) = 1 := by
  have he : (((j:ℝ)*(2*Real.pi):ℝ):ℂ)*Complex.I =
      (j:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by push_cast; ring
  rw [turn,he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]

theorem turn_root (N : ℕ) (j : ℤ) :
    turn ((j:ℝ)*(Real.pi/N)) = rootPhase N j := by
  unfold rootPhase turn
  congr 1
  push_cast
  ring

def ray (p : ℂ) (t : ℝ) := (p * turn t).re
def slope (p : ℂ) (t : ℝ) := -p.re * Real.sin t - p.im * Real.cos t
def oscillation (k : ℝ) (p : ℂ) (j : ℤ) (t : ℝ) :=
  turn (k*ray p t + (j:ℝ)*t)
def incident (k : ℝ) (p : ℂ) (j : ℤ) :=
  ∫ t in (0:ℝ)..2*Real.pi, oscillation k p j t

theorem ray_eq (p : ℂ) (t : ℝ) :
    ray p t = p.re * Real.cos t - p.im * Real.sin t := by
  rw [ray, turn_formula, Complex.mul_re]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]

theorem derivative_ray (p : ℂ) (t : ℝ) : HasDerivAt (ray p) (slope p t) t := by
  have hd := ((Real.hasDerivAt_cos t).const_mul p.re).sub
    ((Real.hasDerivAt_sin t).const_mul p.im)
  rw [show ray p = fun z => p.re*Real.cos z - p.im*Real.sin z from funext (ray_eq p)]
  simp only [mul_neg] at hd
  unfold slope
  rw [neg_mul]
  exact hd

theorem slope_eq (p : ℂ) (t : ℝ) :
    (slope p t : ℂ) = Complex.I/2 * (p * turn t - conj p * turn (-t)) := by
  rw [div_mul_eq_mul_div,eq_div_iff (by norm_num : (2:ℂ) ≠ 0)]
  apply Complex.ext <;>
    simp [slope,turn_formula,Complex.mul_re,Complex.mul_im] <;> ring

theorem oscillation_continuous (k : ℝ) (p : ℂ) (j : ℤ) :
    Continuous (oscillation k p j) := by
  unfold oscillation ray turn
  fun_prop

theorem oscillation_period (k : ℝ) (p : ℂ) (j : ℤ) (t : ℝ) :
    oscillation k p j (t+2*Real.pi) = oscillation k p j t := by
  have hr : ray p (t+2*Real.pi) = ray p t := by simp [ray_eq]
  unfold oscillation
  rw [hr,mul_add,← add_assoc,turn_add,turn_period,mul_one]

theorem oscillation_shift (k : ℝ) (p : ℂ) (j : ℤ) (t b : ℝ) :
    oscillation k (p * turn (-b)) j t =
      turn ((j:ℝ)*b) * oscillation k p j (t-b) := by
  have hr : ray (p * turn (-b)) t = ray p (t-b) := by
    rw [ray,ray,mul_assoc,← turn_add,show -b+t = t-b by ring]
  unfold oscillation
  rw [hr,← turn_add]
  congr 1
  ring

theorem incident_rotation (k : ℝ) (p : ℂ) (j : ℤ) (N : ℕ) :
    incident k (p * turn (-(Real.pi/N))) j = rootPhase N j * incident k p j := by
  let F := oscillation k p j
  let T := 2*Real.pi
  let b := Real.pi/(N:ℝ)
  have hc : Continuous F := oscillation_continuous _ _ _
  have hp : (∫ t in -b..0, F t) = ∫ t in T-b..T, F t := by
    have he : (fun t => F (t+T)) = F := funext (oscillation_period _ _ _)
    have h := intervalIntegral.integral_comp_add_right (a := -b) (b := (0:ℝ)) F T
    rw [he,zero_add,show -b+T=T-b by ring] at h
    exact h
  have hs : (∫ t in (0:ℝ)..T, F (t-b)) = ∫ t in (0:ℝ)..T, F t := by
    rw [intervalIntegral.integral_comp_sub_right,zero_sub]
    have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (-b) 0) (hc.intervalIntegrable 0 (T-b))
    have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 (T-b)) (hc.intervalIntegrable (T-b) T)
    rw [← h₁,← h₂,hp,add_comm]
  have he : oscillation k (p * turn (-b)) j = fun t => rootPhase N j * F (t-b) := by
    funext t
    rw [oscillation_shift,← turn_root]
  unfold incident
  rw [he,intervalIntegral.integral_const_mul,hs]

theorem incident_bound (k : ℝ) (p : ℂ) (j : ℤ) : ‖incident k p j‖ ≤ 2*Real.pi := by
  have hp := Real.pi_pos
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 2*Real.pi) (f := oscillation k p j) (C := (1:ℝ))
    (fun t _ => (turn_unit _).le)
  simpa [incident,abs_of_pos (by positivity : 0 < 2*Real.pi)] using h

def angularDerivative (k : ℝ) (p : ℂ) (j : ℤ) (t : ℝ) : ℂ :=
  ((j:ℂ) * oscillation k p j t +
    ((k:ℂ)*Complex.I/2) * (p * oscillation k p (j+1) t -
      conj p * oscillation k p (j-1) t)) * Complex.I

theorem oscillation_derivative (k : ℝ) (p : ℂ) (j : ℤ) (t : ℝ) :
    HasDerivAt (oscillation k p j) (angularDerivative k p j t) t := by
  have hp : oscillation k p (j+1) t = turn t * oscillation k p j t := by
    unfold oscillation
    rw [← turn_add]
    congr 1
    push_cast
    ring
  have hm : oscillation k p (j-1) t = turn (-t) * oscillation k p j t := by
    unfold oscillation
    rw [← turn_add]
    congr 1
    push_cast
    ring
  have hd := ((derivative_ray p t).const_mul k).add ((hasDerivAt_id' t).const_mul (j:ℝ))
  have hc := (hd.ofReal_comp.mul_const Complex.I).cexp
  have he : angularDerivative k p j t =
      oscillation k p j t * (((k*slope p t + (j:ℝ)*1:ℝ):ℂ) * Complex.I) := by
    rw [angularDerivative,hp,hm]
    push_cast
    rw [slope_eq]
    ring
  rw [he]
  exact hc

/-- The two adjacent modes carry equal moduli of their coefficients,
including the factor one half. -/
theorem incident_relation (k : ℝ) (p : ℂ) (j : ℤ) :
    (j:ℂ) * incident k p j +
      ((k:ℂ)*Complex.I/2) * (p * incident k p (j+1) - conj p * incident k p (j-1)) = 0 := by
  have hi (l : ℤ) : IntervalIntegrable (oscillation k p l) volume 0 (2*Real.pi) :=
    (oscillation_continuous k p l).intervalIntegrable _ _
  have hf := (hi j).const_mul (j:ℂ)
  have hg := (hi (j+1)).const_mul p
  have hh := (hi (j-1)).const_mul (conj p)
  have ht := (hg.sub hh).const_mul ((k:ℂ)*Complex.I/2)
  have hd : IntervalIntegrable (angularDerivative k p j) volume 0 (2*Real.pi) :=
    (hf.add ht).mul_const Complex.I
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => oscillation_derivative k p j t) hd
  have hp : oscillation k p j (2*Real.pi) = oscillation k p j 0 := by
    simpa only [zero_add] using oscillation_period k p j 0
  unfold angularDerivative at hr
  rw [hp,sub_self,intervalIntegral.integral_mul_const,intervalIntegral.integral_add hf ht,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hg hh,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hr
  exact (mul_eq_zero.mp hr).resolve_right Complex.I_ne_zero

theorem incident_iteration {k : ℝ} (hk : 0 ≤ k) (p : ℂ) (j : ℤ) :
    (j.natAbs:ℝ)*‖incident k p j‖ ≤
      k*‖p‖/2 * (‖incident k p (j+1)‖ + ‖incident k p (j-1)‖) := by
  have h := congrArg norm (eq_neg_of_add_eq_zero_left (incident_relation k p j))
  have hj : ‖(j:ℂ)‖ = (j.natAbs:ℝ) := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [norm_mul,hj,norm_neg,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hk,
    Complex.norm_I,mul_one,Complex.norm_ofNat] at h
  rw [h]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ k/2)).trans_eq ?_
  rw [norm_mul,norm_mul,Complex.norm_conj]
  ring

/-- The constants use the support radius 1/4 and k ≤ 2N/e. For any
index with |j| ≥ N/4, the adjacent-mode maximum contracts by 2/e. -/
def ratio : ℝ := 2 / Real.exp 1

theorem ratio_pos : 0 < ratio := div_pos (by norm_num) (Real.exp_pos _)

theorem ratio_lt : ratio < 1 := by
  rw [ratio,div_lt_one (Real.exp_pos _)]
  linarith [Real.exp_one_gt_d9]

theorem contract {N : ℕ} (hN : 0 < N) {k : ℝ}
    (hk : 0 ≤ k) (hK : k ≤ 2*N/Real.exp 1)
    {p : ℂ} (hp : ‖p‖ ≤ 1/4) {j : ℤ} (hj : N ≤ 4*j.natAbs)
    {B : ℝ} (hl : ‖incident k p (j-1)‖ ≤ B) (hr : ‖incident k p (j+1)‖ ≤ B) :
    ‖incident k p j‖ ≤ ratio * B := by
  have hb := (norm_nonneg _).trans hl
  have hj' : 0 < (j.natAbs:ℝ) := by exact_mod_cast (show 0 < j.natAbs by omega)
  apply le_of_mul_le_mul_left _ hj'
  refine (incident_iteration hk p j).trans ?_
  have hnr : (N:ℝ) ≤ 4*(j.natAbs:ℝ) := by exact_mod_cast hj
  calc
    _ ≤ (2*N/Real.exp 1)*(1/4)/2 * (B+B) := by gcongr
    _ = (N:ℝ)/4 * (ratio * B) := by unfold ratio; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg ratio_pos.le hb)

/-- No integrality restriction on the measurement frequency k. -/
theorem angular_tail {N : ℕ} (hN : 0 < N) {k : ℝ}
    (hk : 0 ≤ k) (hK : k ≤ 2*N/Real.exp 1)
    {p : ℂ} (hp : ‖p‖ ≤ 1/4) (r : ℕ) (j : ℤ)
    (hj : N+4*r ≤ 4*j.natAbs) :
    ‖incident k p j‖ ≤ ratio^r * (2*Real.pi) := by
  induction r generalizing j with
  | zero => simpa only [pow_zero,one_mul] using incident_bound k p j
  | succ r ih =>
    rw [pow_succ',mul_assoc]
    exact contract hN hk hK hp (by omega) (ih (j-1) (by omega)) (ih (j+1) (by omega))

theorem selected_tail {N : ℕ} (hN : 0 < N) {k : ℝ}
    (hk : 0 ≤ k) (hK : k ≤ 2*N/Real.exp 1)
    {p : ℂ} (hp : ‖p‖ ≤ 1/4) (j : ℤ) (hj : N ≤ 2*j.natAbs) :
    ‖incident k p j‖ ≤ ratio^(N/4) * (2*Real.pi) :=
  angular_tail hN hk hK hp _ j (by omega)

/-- An injective enumeration provides a square-summable majorant for
all angular columns, so a pointwise bound is never summed infinitely. -/
def index (j : ℤ) := if j < 0 then 2*j.natAbs else 2*j.natAbs + 1
def majorant (j : ℤ) : ℝ := 1 / (index j : ℝ)^2
def totalWeight := ∑' j : ℤ, majorant j
def prefactor (k : ℝ) := 2*(1+k/4)*(2*Real.pi)
def decay (N : ℕ) := ratio^(N/4 - 1)

theorem index_injective : Function.Injective index := by
  intro i j he
  unfold index at he
  split at he <;> split at he <;> omega

theorem index_pos (j : ℤ) : 0 < (index j : ℝ) := by
  exact_mod_cast (show 0 < index j by unfold index; split <;> omega)

theorem majorant_pos (j : ℤ) : 0 < majorant j :=
  one_div_pos.mpr (pow_pos (index_pos _) _)

theorem majorant_summable : Summable majorant := by
  have h : Summable (fun n : ℕ => 1/(n:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  exact h.comp_injective index_injective

theorem decay_pos (N : ℕ) : 0 < decay N := pow_pos ratio_pos _

theorem weighted_incident {k : ℝ} (hk : 0 ≤ k) {p : ℂ} (hp : ‖p‖ ≤ 1/4)
    {j : ℤ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ‖incident k p j‖ ≤ D* (2*Real.pi))
    (hl : ‖incident k p (j-1)‖ ≤ D * (2*Real.pi))
    (hr : ‖incident k p (j+1)‖ ≤ D * (2*Real.pi)) :
    ‖incident k p j‖^2 ≤ (prefactor k*D)^2 * majorant j := by
  have hf : (j.natAbs:ℝ)*‖incident k p j‖ ≤ k/4 * (D * (2*Real.pi)) := by
    refine (incident_iteration hk p j).trans ?_
    calc
      _ ≤ k*(1/4)/2 * (D*(2*Real.pi) + D*(2*Real.pi)) := by gcongr
      _ = _ := by ring
  have hi : (index j:ℝ) ≤ 2*((j.natAbs:ℝ)+1) := by
    exact_mod_cast (show index j ≤ 2*(j.natAbs+1) by unfold index; split <;> omega)
  have hm : ‖incident k p j‖ * (index j:ℝ) ≤ prefactor k * D := by
    calc
      _ ≤ ‖incident k p j‖ * (2*((j.natAbs:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ = 2*((j.natAbs:ℝ)*‖incident k p j‖ + ‖incident k p j‖) := by ring
      _ ≤ 2*(k/4*(D*(2*Real.pi))+D*(2*Real.pi)) :=
        mul_le_mul_of_nonneg_left (add_le_add hf hb) (by norm_num)
      _ = _ := by unfold prefactor; ring
  have hs := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (index_pos _).le) hm 2
  rw [mul_pow] at hs
  rw [majorant,← mul_div_assoc,mul_one,le_div_iff₀ (pow_pos (index_pos _) _)]
  exact hs

theorem all_columns {k : ℝ} (hk : 0 ≤ k) {p : ℂ} (hp : ‖p‖ ≤ 1/4) (j : ℤ) :
    ‖incident k p j‖^2 ≤ prefactor k^2 * majorant j := by
  have hb (l : ℤ) : ‖incident k p l‖ ≤ 1*(2*Real.pi) := by
    simpa only [one_mul] using incident_bound k p l
  simpa only [mul_one] using weighted_incident hk hp zero_le_one (hb j) (hb _) (hb _)

theorem high_columns {N : ℕ} (hN : 4 ≤ N) {k : ℝ}
    (hk : 0 ≤ k) (hK : k ≤ 2*N/Real.exp 1)
    {p : ℂ} (hp : ‖p‖ ≤ 1/4) (j : ℤ) (hj : N ≤ 2*j.natAbs) :
    ‖incident k p j‖^2 ≤ (prefactor k * decay N)^2 * majorant j := by
  have ht := angular_tail (by omega : 0 < N) hk hK hp (N/4-1)
  exact weighted_incident hk hp (decay_pos N).le (ht j (by omega))
    (ht (j-1) (by omega)) (ht (j+1) (by omega))

#print axioms turn_add
#print axioms turn_zero
#print axioms turn_unit
#print axioms turn_formula
#print axioms turn_period
#print axioms turn_root
#print axioms ray_eq
#print axioms derivative_ray
#print axioms slope_eq
#print axioms oscillation_continuous
#print axioms oscillation_period
#print axioms oscillation_shift
#print axioms incident_rotation
#print axioms incident_bound
#print axioms oscillation_derivative
#print axioms incident_relation
#print axioms incident_iteration
#print axioms ratio_pos
#print axioms ratio_lt
#print axioms contract
#print axioms angular_tail
#print axioms selected_tail
#print axioms index_injective
#print axioms index_pos
#print axioms majorant_pos
#print axioms majorant_summable
#print axioms decay_pos
#print axioms weighted_incident
#print axioms all_columns
#print axioms high_columns

end Helmholtz.Optimality.AngularParity
end
