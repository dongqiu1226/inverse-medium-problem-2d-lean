import InxSelection

/-!
Paper 2055–2059. Instead of summing the factorial bound with a moving
cutoff, use u=log(N/K) in the previously proved tilted Bessel bound.
This yields exponential decay in N log(e+N/K), including arbitrarily
large N/K. It applies to the full nonlinear far field.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Radial Helmholtz.Simple.CircularData
open Helmholtz.Optimality.AngularParity.Disk.Wide

def logWeight (N K : ℝ) := Real.log (Real.exp 1 + N/K)
def loss (N K : ℝ) := Real.exp (-(N*logWeight N K/4))
def pay (k u : ℝ) (i : ℤ) := Real.exp (k/4*Real.sinh u - i.natAbs*u)
def fee (k₀ B : ℝ) :=
  ‖periodC‖ * (Real.sqrt (8*π*k₀))⁻¹ * (4*B) * area μ

theorem large_ratio {K N : ℝ} (hk : 0 < K) (hn : Real.exp 4 * K ≤ N) :
    0 < N ∧ K ≤ N ∧ K ≤ 2*N / Real.exp 1 ∧ 4 ≤ Real.log (N/K) := by
  have h₁ : Real.exp 1 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
  have h₂ : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hp := (mul_pos (Real.exp_pos 4) hk).trans_le hn
  have hm := (mul_le_mul_of_nonneg_right h₁ hk.le).trans hn
  refine ⟨hp, (le_mul_of_one_le_left hk.le h₂).trans hm,?_,?_⟩
  · rw [le_div_iff₀ (Real.exp_pos _)]
    nlinarith
  · exact (Real.le_log_iff_exp_le (by positivity)).mpr ((le_div_iff₀ hk).mpr hn)

theorem log_upper {K N : ℝ} (hk : 0 < K) (hn : Real.exp 4 * K ≤ N) :
    logWeight N K ≤ 2 * Real.log (N/K) := by
  obtain ⟨hp,_,_,hl⟩ := large_ratio hk hn
  have hx : Real.exp 1 ≤ N/K :=
    (Real.exp_le_exp.mpr (by norm_num : (1:ℝ) ≤ 4)).trans ((le_div_iff₀ hk).mpr hn)
  have hy : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.log (Real.exp 1 * (N/K)) := Real.log_le_log (by positivity)
      (by nlinarith [show 0 ≤ N/K by positivity])
    _ = 1 + Real.log (N/K) := by rw [Real.log_mul (by positivity) (by positivity),Real.log_exp]
    _ ≤ _ := by linarith

theorem tilt_cost {k K N : ℝ} (hk : 0 < k) (hK : k ≤ K) (hn : Real.exp 4*K ≤ N) :
    2*(k/4*Real.sinh (Real.log (N/K))) ≤ N/4 := by
  have hK' := hk.trans_le hK
  have hp := (large_ratio hK' hn).1
  have he : Real.sinh (Real.log (N/K)) ≤ (N/K)/2 := by
    rw [Real.sinh_eq,Real.exp_log (by positivity)]
    linarith [Real.exp_pos (-Real.log (N/K))]
  have hh : k * (N/K) ≤ N :=
    (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ N/K)).trans_eq
      (by field_simp)
  nlinarith [mul_le_mul_of_nonneg_left he hk.le]

theorem pair_pay {k K : ℝ} {N : ℕ} (hk : 0 < k) (hK : k ≤ K)
    (hn : Real.exp 4*K ≤ N) {i j : ℤ} (hij : N ≤ i.natAbs+j.natAbs) :
    pay k (Real.log (N/K)) i * pay k (Real.log (N/K)) j ≤
      loss N K * Real.exp (-1)^i.natAbs * Real.exp (-1)^j.natAbs := by
  have hK' := hk.trans_le hK
  have hh : (N:ℝ) ≤ (i.natAbs:ℝ)+j.natAbs := by exact_mod_cast hij
  have hl := (large_ratio hK' hn).2.2.2
  have ht := tilt_cost hk hK hn
  have hu := log_upper hK' hn
  have hp : 0 ≤ (N:ℝ) := by positivity
  have hx := mul_le_mul_of_nonneg_left hu hp
  have hy := mul_nonneg (sub_nonneg.mpr hh)
    (sub_nonneg.mpr (by linarith : 1 ≤ Real.log ((N:ℝ)/K)))
  have hz := mul_le_mul_of_nonneg_left hl hp
  rw [pay,pay,loss,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem mode_pay {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (i : ℤ) :
    ‖radialColumns hk.le i‖ ≤ Real.sqrt (area μ) * pay k u i := by
  have h₁ := hu.trans (Helmholtz.Radial.ZeroOrder.sinh_lower hu)
  have hb : ∀ᵐ z ∂μ, ‖radialColumns hk.le i z‖^2 ≤ (pay k u i)^2 := by
    filter_upwards [domain_ae,column_cylindrical hk.le i] with z hz he
    rw [he]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    refine (cylindrical_abs k i z).trans
      ((bessel_tilt (mul_nonneg hk.le (norm_nonneg z)) hu _).trans ?_)
    have hh : k*‖z‖ ≤ k/4 :=
      (mul_le_mul_of_nonneg_left (mem_domain.mp hz) hk.le).trans_eq (by ring)
    exact Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right hh h₁) le_rfl)
  have ht := Real.sqrt_le_sqrt (norm_sq_bound hb)
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul area_nonneg,
    Real.sqrt_sq (show 0 ≤ pay k u i from (Real.exp_pos _).le)] at ht
  exact ht

theorem plane_pay {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (i : ℤ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    ‖planeMode c (radialColumns hk.le) i‖ ≤ Real.sqrt (area μ) * pay k u i := by
  rw [planeMode,norm_smul,norm_zpow,hc,one_zpow,one_mul]
  exact mode_pay hk hu i

theorem response_contrast {k B b m : ℝ} {N : ℕ} (hn : 1 ≤ N)
    (hk : 0 < k) (hK : k ≤ N) (hm : 2 ≤ m) (hb : |b| ≤ B)
    (Q : Bool → Response State)
    (hQ : ∀ s, ‖Q s‖ ≤ 2*k^2*(|b|/(N:ℝ)^m)) :
    ‖Q false - Q true‖ ≤ 4*B := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hn' := zero_lt_one.trans_le hN
  have he : k^2 ≤ (N:ℝ)^m := by
    refine (pow_le_pow_left₀ hk.le hK 2).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num <;> exact hm)
  have hx : 2*k^2*(|b|/(N:ℝ)^m) ≤ 2*B := by
    rw [← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos hn' m)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hb
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (norm_sub_le (Q false) (Q true)).trans ?_
  exact (add_le_add ((hQ false).trans hx) ((hQ true).trans hx)).trans_eq (by ring)

theorem prefactor_cut {k₀ k : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k) :
    ‖farPrefactor k‖ ≤ (Real.sqrt (8*π*k₀))⁻¹ := by
  have hp := hk₀.trans_le hk
  change ‖turn (π/4)/(Real.sqrt (8*π*k):ℂ)‖ ≤ _
  rw [norm_div,turn_unit,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),one_div]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk (by positivity)))

theorem matrix_weight {k₀ k K : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k)
    (hK : k ≤ K) {N : ℕ} (hn : Real.exp 4*K ≤ N) {B : ℝ} (hB : 0 ≤ B)
    {Q : Response State} (hQ : ‖Q‖ ≤ 4*B) (i j : ℤ) (hij : N ≤ i.natAbs+j.natAbs) :
    ‖fourierEntry (measurement Q (negativeWave k) (positiveWave k) (farPrefactor k)) (-i) j‖ ≤
      fee k₀ B * loss N K * Real.exp (-1)^i.natAbs * Real.exp (-1)^j.natAbs := by
  have hp := hk₀.trans_le hk
  let u := Real.log ((N:ℝ)/K)
  have hu : 0 ≤ u :=
    le_trans (by norm_num : (0:ℝ) ≤ 4) (large_ratio (hp.trans_le hK) hn).2.2.2
  have ha := area_nonneg (μ := μ)
  have hi := plane_pay hp hu i (c := -Complex.I) (by simp)
  have hj := plane_pay hp hu j (c := Complex.I) (by simp)
  have ht : 0 ≤ pay k u i := (Real.exp_pos _).le
  have hx : 0 ≤ pay k u j := (Real.exp_pos _).le
  rw [entry_modes Q (expansion_negative hp.le) (expansion_positive hp.le),
    neg_neg,norm_mul,norm_mul]
  calc
    _ ≤ ‖periodC‖ * (Real.sqrt (8*π*k₀))⁻¹ *
        (4*B * (Real.sqrt (area μ) * pay k u i) *
          (Real.sqrt (area μ) * pay k u j)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (prefactor_cut hk₀ hk)
        (norm_nonneg _)) ?_ (norm_nonneg _) (by positivity)
      exact ((Q _).le_opNorm _).trans (mul_le_mul
        ((Q.le_opNorm _).trans (mul_le_mul hQ hi (norm_nonneg _) (by positivity)))
        hj (norm_nonneg _) (by positivity))
    _ = fee k₀ B * (pay k u i * pay k u j) := by
      unfold fee
      linear_combination
        (‖periodC‖ * (Real.sqrt (8*π*k₀))⁻¹ * (4*B) * pay k u i * pay k u j) *
          Real.sq_sqrt ha
    _ ≤ _ := by
      rw [mul_assoc (fee k₀ B) (loss N K),mul_assoc (fee k₀ B)]
      exact mul_le_mul_of_nonneg_left (pair_pay hp hK hn hij) (by unfold fee; positivity)

def weightCost := Wide.majorSum 1 (Real.exp (-2)) 0

theorem weight_sum (I : Finset ℤ) :
    (∑ i ∈ I, Real.exp (-2)^i.natAbs) ≤ weightCost := by
  obtain ⟨hs,he⟩ := geometric_sum_int (Real.exp_pos (-2)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))
  exact (hs.sum_le_tsum I (fun i _ ↦ by positivity)).trans he

theorem weight_nonneg : 0 ≤ weightCost := by simpa using weight_sum ∅

theorem block_weight {F : ℝ → ℝ → ℂ} {D : ℝ}
    (h : ∀ i j : ℤ, ‖fourierEntry F (-i) j‖ ≤
      D * Real.exp (-1)^i.natAbs * Real.exp (-1)^j.natAbs)
    (I : Finset ℤ) : block I F ≤ (D * weightCost)^2 := by
  let r (i : ℤ) := Real.exp (-2)^i.natAbs
  have hr (i : ℤ) : (Real.exp (-1)^i.natAbs)^2 = r i := by
    unfold r
    rw [← pow_mul,Nat.mul_comm,pow_mul,sq,← Real.exp_add]
    norm_num
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, D^2 * r i * r j := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      exact (pow_le_pow_left₀ (norm_nonneg _) (h i j) 2).trans_eq (by
        rw [mul_pow,mul_pow,hr,hr])
    _ = D^2 * (∑ i ∈ I, r i)^2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul,← Finset.mul_sum,sq (∑ i ∈ I, r i),mul_assoc]
    _ ≤ _ := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (weight_sum I) 2) (sq_nonneg _)
      exact Finset.sum_nonneg fun _ _ ↦ by positivity

def logConstant (k₀ B : ℝ) := fee k₀ B * weightCost

theorem fee_nonneg (k₀ : ℝ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ fee k₀ B := by
  have ha := area_nonneg (μ := μ)
  unfold fee
  positivity

theorem measured_log {H : Profile} (d : Relations H) (h : Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k K k₀ : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k) (hK : k ≤ K) (hn : Real.exp 4*K ≤ N)
    {F : Bool → ℝ → ℝ → ℂ} (hF : measured H k N (b/(N:ℝ)^m) F) :
    arcError F ≤ logConstant k₀ B * loss N K := by
  have hp := hk₀.trans_le hk
  obtain ⟨_,hn',hK',_⟩ := large_ratio (hp.trans_le hK) hn
  obtain ⟨Q,hQ⟩ := shared_response d h hLimit hB hN hlarge hm hb hp (hK.trans hK') hF
  have hu := response_contrast hN hp (hK.trans hn') hm hb Q (fun s ↦ (hQ s).1)
  have hf := fun i ↦ (hQ i).2
  have he (i j : ℤ) : ‖fourierEntry (gapSignal F) (-i) j‖ ≤
      fee k₀ B * loss N K * Real.exp (-1)^i.natAbs * Real.exp (-1)^j.natAbs := by
    by_cases hz : fourierEntry (gapSignal F) (-i) j = 0
    · have hh := fee_nonneg k₀ hB
      rw [hz,norm_zero]
      unfold loss
      positivity
    obtain ⟨w,hw⟩ := parity_rule d h hLimit hB hN hlarge hm hb hp (hK.trans hK') hF i j hz
    rw [response_gap hf]
    exact matrix_weight hk₀ hk hK hn hB hu i j (total_order hw)
  have ht := measured_parseval d h hLimit hB hN hlarge hm hb hp (hK.trans hK') hF
  have hl := le_of_tendsto ht (Eventually.of_forall (block_weight he))
  have hs := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_sq (show 0 ≤ arcError F from Real.sqrt_nonneg _),
    Real.sqrt_sq (show 0 ≤ fee k₀ B * loss N K * weightCost by
      exact mul_nonneg (mul_nonneg (fee_nonneg k₀ hB) (Real.exp_pos _).le) weight_nonneg)] at hs
  exact hs.trans_eq (by unfold logConstant; ring)

#print axioms large_ratio
#print axioms log_upper
#print axioms tilt_cost
#print axioms pair_pay
#print axioms mode_pay
#print axioms plane_pay
#print axioms response_contrast
#print axioms prefactor_cut
#print axioms matrix_weight
#print axioms weight_sum
#print axioms weight_nonneg
#print axioms block_weight
#print axioms fee_nonneg
#print axioms measured_log

end Helmholtz.Optimality.AngularParity.Disk.LogTail
end
