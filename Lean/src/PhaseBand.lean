import PhaseSingle

/-!
Lemma 5.4, continuous frequencies. Compare two points inside the same
interval. The shift is chosen after fixing the two endpoints, never by
passing to a discrete frequency sequence. The amplitudes may be complex
and need not coincide, but they must be fixed across this interval.
-/
noncomputable section
namespace Helmholtz.Simple.PhaseLift
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def clipped (K x : ℝ) := min 1 (K*|x|)

theorem select_shift {K : ℝ} (hk : 0 < K) (x : ℝ) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ K/2 ∧ clipped K x / π ≤ gap (d*x) := by
  have ha : 0 ≤ |x| := abs_nonneg _
  by_cases hs : K*|x| ≤ 2
  · refine ⟨K/2,by positivity,le_rfl,?_⟩
    have h : |K/2*x| = K/2*|x| := by rw [abs_mul,abs_of_pos (by positivity : 0 < K/2)]
    have hm : |K/2*x| ≤ π := by rw [h]; linarith [Real.pi_gt_three]
    refine le_trans ?_ (gap_lower hm)
    rw [h]
    calc
      _ ≤ K*|x|/π := div_le_div_of_nonneg_right (min_le_right _ _) Real.pi_pos.le
      _ = _ := by ring
  · have hx : 0 < |x| := lt_of_le_of_ne ha (by
      intro he
      rw [← he,mul_zero] at hs
      norm_num at hs)
    refine ⟨1/|x|,by positivity,(div_le_iff₀ hx).mpr (by linarith),?_⟩
    have he : |1/|x| * x| = 1 := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 1/|x|),div_mul_cancel₀ _ hx.ne']
    refine le_trans ?_ (gap_lower (x := 1/|x| * x) (by rw [he]; linarith [Real.pi_gt_three]))
    rw [he,mul_one]
    exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (by norm_num)) Real.pi_pos.le

theorem two_samples {E : ℝ → ℝ} (hc : Continuous E) (hp : ∀ k, 0 ≤ E k)
    {K d C : ℝ} (hk : 0 < K) (hd : 0 ≤ d) (hdk : d ≤ K/2)
    (h : ∀ t, C ≤ 2*(E t+E (d+t))) :
    K*C ≤ 8 * (∫ t in (0:ℝ)..K, E t) := by
  have h₀ : 0 ≤ K/2 := by positivity
  have hd' : Continuous (fun t => E (d+t)) := hc.comp (continuous_const.add continuous_id)
  have h₁ := stretch_integral hc hp h₀ (le_refl (0:ℝ))
    (show 0+1*(K/2) ≤ K by linarith) le_rfl
  have h₂ := stretch_integral hc hp h₀ hd (show d+1*(K/2) ≤ K by linarith) le_rfl
  simp only [one_mul,zero_add] at h₁ h₂
  have hE := hc.intervalIntegrable (μ := volume) 0 (K/2)
  have hE' := hd'.intervalIntegrable (μ := volume) 0 (K/2)
  have h₃ := intervalIntegral.integral_mono_on h₀ (f := fun _ => C)
    intervalIntegrable_const ((hE.add hE').const_mul 2) (fun t _ => h t)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_const_mul,Pi.add_apply,intervalIntegral.integral_add hE hE'] at h₃
  linarith

def channel (A B : ℂ) (u v k : ℝ) := A * wave (k*u) - B * wave (k*v)
def intensity (A B : ℂ) (u v k : ℝ) := ‖channel A B u v k‖^2

theorem intensity_cont (A B : ℂ) (u v : ℝ) : Continuous (intensity A B u v) := by
  unfold intensity channel wave
  fun_prop

theorem demodulate (A B : ℂ) (u v k : ℝ) :
    intensity A B u v k = ‖A * wave (k*(u-v)) - B‖^2 := by
  have he : channel A B u v k = (A * wave (k*(u-v))-B) * wave (k*v) := by
    rw [channel,sub_mul,mul_assoc,← wave_add,show k*(u-v)+k*v=k*u by ring]
  rw [intensity,he,norm_mul,wave_norm,mul_one]

theorem pair_floor (A B : ℂ) (u v k d : ℝ) :
    (‖A‖ * gap (d*(u-v)))^2 ≤ 2 *
      (intensity A B u v k + intensity A B u v (d+k)) := by
  let X := A * wave ((d+k)*(u-v))-B
  let Y := A * wave (k*(u-v))-B
  have he : ‖X-Y‖ = ‖A‖ * gap (d*(u-v)) := by
    have h₀ : X-Y = A*(wave ((d+k)*(u-v))-wave (k*(u-v))) := by unfold X Y; ring
    rw [h₀,norm_mul,← gap_dist,add_mul,add_sub_cancel_right]
  rw [← he,demodulate,demodulate]
  change ‖X-Y‖^2 ≤ 2 * (‖Y‖^2+‖X‖^2)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le X Y) 2,
    sq_nonneg (‖X‖-‖Y‖)]

theorem band_lower (A B : ℂ) (u v k₀ : ℝ) {K : ℝ} (hk : 0 < K) :
    K * (‖A‖ * (clipped K (u-v) / π))^2 ≤
      8 * (∫ k in k₀..k₀+K, intensity A B u v k) := by
  obtain ⟨d,hd,hdk,hdp⟩ := select_shift hk (u-v)
  let E := fun t => intensity A B u v (k₀+t)
  have hc : Continuous E := (intensity_cont A B u v).comp (continuous_const.add continuous_id)
  have he : (∫ t in (0:ℝ)..K, E t) = ∫ k in k₀..k₀+K, intensity A B u v k := by
    unfold E
    rw [intervalIntegral.integral_comp_add_left,add_zero]
  rw [← he]
  refine two_samples hc (fun _ => sq_nonneg _) hk hd hdk ?_
  intro t
  have h₁ := pair_floor A B u v (k₀+t) d
  rw [show d+(k₀+t)=k₀+(d+t) by ring] at h₁
  have hz : 0 ≤ clipped K (u-v) := le_min zero_le_one (by positivity)
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hdp (norm_nonneg A)) 2).trans h₁

#print axioms select_shift
#print axioms two_samples
#print axioms intensity_cont
#print axioms demodulate
#print axioms pair_floor
#print axioms band_lower
end Helmholtz.Simple.PhaseLift
end
