import HourERiesz

/-! A dyadic proof of the endpoint kernel decay. For an order d
homogeneous symbol the rescaled low-frequency remainder loses the
factor 2^(-2-d). The difference between consecutive cutoffs is smooth
on an annulus. One extra Schwartz power absorbs this difference in
the induction, including at the borderline orders d=0 and d=1. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data (Plane)
open Helmholtz.Nontrapping (cut smoothCut bump turn chart cut_support cut_unit)
open MeasureTheory Set Filter Metric FourierTransform
open scoped Real Topology ContDiff SchwartzMap
set_option maxHeartbeats 3000000

variable {d p n : ℕ} {A B R t : ℝ} {F : SpectrumE}

theorem dyadicE_step (hp : 1 ≤ p) (ht : 1 < t) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : 2^(p+2)*B ≤ A) :
    (1/2:ℝ)^p*(A/(1+1/2*t)^p) + B/t^(p+1) ≤ A/(1+t)^p := by
  have ht' : 0 < t := by linarith
  have he : (1/2:ℝ)^p*(A/(1+1/2*t)^p) = A/(2+t)^p := by
    rw [show 2+t = 2*(1+1/2*t) by ring,mul_pow,div_pow,one_pow]
    field_simp
  have h₁ : A/(2+t)^p ≤ (A/(1+t)^p)*((1+t)/(2+t)) := by
    have hu : ((1+t)/(2+t))^p ≤ (1+t)/(2+t) := by
      simpa only [pow_one] using pow_le_pow_of_le_one
        (show 0 ≤ (1+t)/(2+t) by positivity)
        ((div_le_one (by positivity)).mpr (by linarith)) hp
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ A/(1+t)^p))
    rw [div_pow]
    exact le_of_eq (by field_simp)
  have h₂ : B/t^(p+1) ≤ (A/(1+t)^p)*(1/(2+t)) := by
    rw [div_mul_div_comm,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ B*((2*t)^p*(4*t)) := by gcongr <;> linarith
      _ = 2^(p+2)*B*t^(p+1) := by rw [mul_pow,pow_add,pow_succ t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  rw [he]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← mul_add,← add_div,show (1+t)+1 = 2+t by ring,div_self (by positivity),mul_one]

theorem dyadicE_decay {u : Plane → ℝ} (hp : 1 ≤ p)
    (hu : ∀ x, |u x| ≤ A) (hb : 0 ≤ B)
    (h : ∀ x, ‖x‖^(p+1)*|u x-(1/2:ℝ)^p*u ((1/2:ℝ) • x)| ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |u x| ≤ C/(1+‖x‖)^p := by
  have ha := (abs_nonneg _).trans (hu 0)
  let C := 2^p*A+2^(p+2)*B+1
  have hc : 0 < C := by unfold C; positivity
  have h₁ : 2^p*A ≤ C := by
    unfold C
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) zero_le_one
  have h₂ : 2^(p+2)*B ≤ C := by
    unfold C
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) zero_le_one
  have base (x : Plane) (hx : ‖x‖ ≤ 1) : |u x| ≤ C/(1+‖x‖)^p := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+‖x‖ ≤ 2) p)
      (hu x) (abs_nonneg _) (by positivity)).trans h₁
  have aux (n : ℕ) : ∀ x, ‖x‖ ≤ n → |u x| ≤ C/(1+‖x‖)^p := by
    induction n with
    | zero =>
      intro x hx
      exact base x (by push_cast at hx; linarith)
    | succ n ih =>
      intro x hx
      rcases le_or_gt ‖x‖ 1 with hh|hh
      · exact base x hh
      have he : ‖(1/2:ℝ) • x‖ = 1/2*‖x‖ := by
        rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
      have ht := ih ((1/2:ℝ) • x) (by
        rw [he]
        push_cast at hx
        have hn : n ≠ 0 := by
          intro hz
          simp [hz] at hx
          exact hh.not_ge hx
        have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        linarith only [hx,hn'])
      rw [he] at ht
      have hp' : 0 < ‖x‖ := by linarith
      have hu' : |u x-(1/2:ℝ)^p*u ((1/2:ℝ) • x)| ≤ B/‖x‖^(p+1) := by
        rw [le_div_iff₀ (by positivity),mul_comm]
        exact h x
      refine le_trans ?_ (dyadicE_step hp hh hc.le hb h₂)
      have hl : |(1/2:ℝ)^p*u ((1/2:ℝ) • x)| ≤
          (1/2:ℝ)^p*(C/(1+1/2*‖x‖)^p) := by
        rw [abs_mul,abs_of_nonneg (show 0 ≤ (1/2:ℝ)^p by positivity)]
        exact mul_le_mul_of_nonneg_left ht (by positivity)
      exact (abs_le.mpr (by constructor <;>
        linarith only [(abs_le.mp hl).1,(abs_le.mp hl).2,(abs_le.mp hu').1,(abs_le.mp hu').2]))
  refine ⟨C,hc,?_⟩
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact aux n x hn.le

structure HomogeneousE (F : SpectrumE) (d : ℕ) : Prop where
  meas : Measurable F
  smooth : ∀ ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ F ξ
  scale : ∀ r : ℝ, 0 < r → ∀ ξ, F (r • ξ) = r^d • F ξ
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ, ‖ξ‖ ≤ 1 → ‖F ξ‖ ≤ B

def sliceE (F : SpectrumE) (r : ℝ) (ξ : Plane) := cut (r⁻¹ • ξ)*F ξ
def shellE (F : SpectrumE) := sliceE F 1 - sliceE F (1/2)

theorem sliceE_zero (hr : 0 < R) (F : SpectrumE) {ξ : Plane} (h : R ≤ ‖ξ‖) :
    sliceE F R ξ = 0 := by
  unfold sliceE
  rw [cut_support hr _ ?_,zero_mul]
  rw [mul_smul,smul_inv_smul₀ hr.ne',mem_ball,dist_zero_right,chart.norm_map,
    norm_smul,Real.norm_of_nonneg (by unfold turn; positivity),not_lt]
  exact mul_le_mul (by unfold turn; linarith [Real.pi_gt_three]) h hr.le
    (by unfold turn; positivity)

theorem HomogeneousE.int (h : HomogeneousE F d) (hr : 0 < R) :
    Integrable (sliceE F R) := by
  obtain ⟨B,hb,hf⟩ := h.bounded
  have hc : Continuous cut := Complex.continuous_ofReal.comp smoothCut.continuous
  apply BandE.integrable (R:=R) (A:=R^d*B)
  refine ⟨by positivity,(hc.comp ((continuous_const (y := R⁻¹)).smul (continuous_id (X := Plane)))).measurable.mul h.meas,
    ?_,fun ξ hx => sliceE_zero hr _ hx⟩
  intro ξ
  rcases le_or_gt R ‖ξ‖ with hx|hx
  · rw [sliceE_zero hr _ hx,norm_zero]
    positivity
  have ht : ‖R⁻¹ • ξ‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hr,mul_one]
    exact hx.le
  have he := h.scale R hr (R⁻¹ • ξ)
  rw [smul_inv_smul₀ hr.ne'] at he
  rw [sliceE,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (cut_unit _)).trans ?_
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hf _ ht) (by positivity)

theorem HomogeneousE.annulus (h : HomogeneousE F d) :
    ContDiff ℝ ∞ (shellE F) ∧ HasCompactSupport (shellE F) := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro ξ
    by_cases hx : ξ = 0
    · subst ξ
      apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      have ht := smoothCut.rIn_pos
      filter_upwards [ball_mem_nhds (0:Plane) (show 0 < smoothCut.rIn/2 by positivity)] with y hy
      rw [mem_ball,dist_zero_right] at hy
      have hk (r : ℝ) (hr : 1/2 ≤ r) : cut (r⁻¹ • y) = 1 := by
        have hp : 0 < r := by linarith
        have he : r⁻¹ • y ∈ closedBall (0:Plane) smoothCut.rIn := by
          rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity),
            inv_mul_le_iff₀ hp]
          nlinarith
        change ((smoothCut (r⁻¹ • y) : ℝ):ℂ) = 1
        rw [smoothCut.one_of_mem_closedBall he,Complex.ofReal_one]
      simp only [shellE,Pi.sub_apply,sliceE,hk 1 (by norm_num),hk (1/2) le_rfl,sub_self]
    have hc : ContDiff ℝ ∞ cut := Complex.ofRealCLM.contDiff.comp smoothCut.contDiff
    have hu (r : ℝ) : ContDiffAt ℝ ∞ (sliceE F r) ξ :=
      (hc.comp (show ContDiff ℝ ∞ (fun y : Plane => r⁻¹ • y) by fun_prop)).contDiffAt.mul
        (h.smooth ξ hx)
    exact (hu _).sub (hu _)
  apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) 1)
  intro ξ hx
  have hy := (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)).le
  rw [shellE,Pi.sub_apply,sliceE_zero one_pos _ hy,
    sliceE_zero (by norm_num : (0:ℝ)<1/2) _ (by linarith : 1/2 ≤ ‖ξ‖),sub_self]

theorem HomogeneousE.scaling (h : HomogeneousE F d) (hr : 0 < R) (x : Plane) :
    inverseE (sliceE F R) x = R^(d+2)*inverseE (sliceE F 1) (R • x) := by
  let G := fun ξ => Real.fourierChar (-inner ℝ ξ (-x)) • sliceE F R ξ
  have hc : (∫ ξ, G ξ) = R^2 • ∫ η : Plane, G (R • η) := by
    have h' := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane)
      (fun η => G (R • η)) hr.le
    simpa only [smul_inv_smul₀ hr.ne',show Module.finrank ℝ Plane = 2 from
      finrank_euclideanSpace_fin] using h'
  have he : 𝓕⁻ (sliceE F R) x = R^(d+2) • 𝓕⁻ (sliceE F 1) (R • x) := by
    rw [Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,
      Real.fourier_eq,Real.fourier_eq]
    change (∫ ξ, G ξ) = _
    rw [hc,← integral_smul,← integral_smul]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [G,sliceE,inv_smul_smul₀ hr.ne',h.scale R hr,inv_one,one_smul,
      inner_neg_right,real_inner_smul_left,real_inner_smul_right,neg_neg]
    rw [mul_smul_comm,smul_comm (Real.fourierChar _) (R^d),smul_smul,
      pow_add,mul_comm (R^2)]
  unfold inverseE
  rw [he,Complex.smul_re,smul_eq_mul]

theorem HomogeneousE.decay (h : HomogeneousE F d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ x,
      |inverseE (sliceE F R) x| ≤ C*(R/(1+R*‖x‖))^(d+2) := by
  obtain ⟨hc,hk⟩ := h.annulus
  let β : 𝓢(Plane,ℂ) := hk.toSchwartzMap hc
  obtain ⟨B,hb,hf⟩ := (𝓕 β).decay ((d+2)+1) 0
  have hu (x : Plane) : |inverseE (sliceE F 1) x| ≤ ∫ ξ, ‖sliceE F 1 ξ‖ := by
    rw [inverseE,Real.fourierInv_eq_fourier_neg]
    exact (Complex.abs_re_le_norm _).trans
      (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
        (innerₗ Plane) (sliceE F 1) (-x))
  have hh (x : Plane) : ‖x‖^(d+2+1)*
      |inverseE (sliceE F 1) x-(1/2:ℝ)^(d+2)*inverseE (sliceE F 1) ((1/2:ℝ) • x)| ≤ B := by
    rw [← h.scaling (by norm_num : (0:ℝ)<1/2),
      ← inverseE_sub (h.int one_pos) (h.int (by norm_num : (0:ℝ)<1/2))]
    have hv := hf (-x)
    rw [norm_iteratedFDeriv_zero,norm_neg,SchwartzMap.fourier_coe] at hv
    rw [inverseE,Real.fourierInv_eq_fourier_neg]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans hv
  obtain ⟨C,hC,hb'⟩ := dyadicE_decay (p:=d+2) (by omega) hu hb.le hh
  refine ⟨C,hC,?_⟩
  intro r hr x
  rw [h.scaling hr,abs_mul,abs_of_pos (by positivity : 0 < r^(d+2))]
  refine (mul_le_mul_of_nonneg_left (hb' (r • x)) (by positivity)).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg hr.le,div_pow]
  ring

end Helmholtz.Simple.Upper
end
