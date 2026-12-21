import WFC0Final
import Helmholtz.SpectralConstruction

/- Section 6, detection. Transfer the actual Section 4 multiplier
   to the cyclic Fourier coordinates of the constructed lenses. -/
noncomputable section
open Set MeasureTheory Filter Helmholtz.Data Helmholtz.Nontrapping
open Helmholtz.Main Helmholtz.Critical Helmholtz.Critical.WFC0
open scoped FourierTransform Real ContDiff Topology
namespace Helmholtz.Instability.Strip.Band

theorem transfer (p m : Medium) (w : ℝ → ℝ) :
    (∫ z : ℂ, w ‖z‖ * Nontrapping.density (mediumProfile p m) z) =
      ∫ ξ, w (angular ξ) * density p m ξ := by
  let G := fun ξ => w (angular ξ) * density p m ξ
  have ht : 0 < turn := by unfold turn; positivity
  have hs : (∫ ξ : Helmholtz.Data.Plane, G (turn⁻¹ • ξ)) = turn ^ 2 * ∫ ξ, G ξ := by
    have t := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Helmholtz.Data.Plane) G ht.le
    rw [show Module.finrank ℝ Helmholtz.Data.Plane = 2 from finrank_euclideanSpace_fin, smul_eq_mul] at t
    exact t
  rw [← MeasureTheory.integral_comp chart (fun z => w ‖z‖ * Nontrapping.density (mediumProfile p m) z)]
  calc
    _ = ∫ ξ : Helmholtz.Data.Plane, (turn⁻¹)^2 * G (turn⁻¹ • ξ) := by
      apply integral_congr_ae
      filter_upwards with ξ
      have h : angular (turn⁻¹ • ξ) = ‖ξ‖ := by
        change ‖turn • (turn⁻¹ • ξ)‖ = _
        rw [smul_inv_smul₀ ht.ne']
      simp only [Function.comp_apply,G,h,chart.norm_map,Nontrapping.density,mediumProfile,
        chart.symm_apply_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),mul_pow]
      change w ‖ξ‖ * ((turn⁻¹)^2 * density p m (turn⁻¹ • ξ)) = _
      ring
    _ = _ := by rw [integral_const_mul,hs,← mul_assoc,← mul_pow,inv_mul_cancel₀ ht.ne',one_pow,one_mul]

theorem transfer_negative (p m : Medium) :
    negativeNorm (mediumProfile p m) = normAt p m negative := by
  unfold negativeNorm negativeDensity weight normAt
  rw [transfer p m (fun t => (Real.sqrt (1+t^2))⁻¹)]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  unfold negative
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + angular ξ ^ 2),
    show (-(1/4:ℝ)) * ((2:ℕ):ℝ) = -(1/2) by norm_num, Real.rpow_neg (by positivity)]

theorem transfer_quarter (p m : Medium) (R : ℝ) :
    quarterClosed (mediumProfile p m) R = normAt p m (trunc R) := by
  let w := fun t : ℝ => if t ≤ R then Real.sqrt (Real.sqrt (1+t^2)) else 0
  unfold quarterClosed normAt
  congr 1
  rw [← integral_indicator measurableSet_closedBall]
  refine Eq.trans ?_ ((transfer p m w).trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    by_cases hz : ‖z‖ ≤ R <;>
      simp [Set.indicator, Metric.mem_closedBall, dist_zero_right, hz, w, quarterDensity, weight]
  · apply integral_congr_ae
    filter_upwards with ξ
    by_cases h : angular ξ ≤ R
    · simp only [w,if_pos h,trunc,Set.indicator_of_mem (show ξ ∈ {x | angular x ≤ R} from h)]
      have hn : 0 ≤ 1+angular ξ^2 := by positivity
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hn,
        ← Real.rpow_mul_natCast hn]
      norm_num
    · simp [w,h,trunc,Set.indicator]

variable {S : Set Medium} {F : Forward}

theorem capture (r : RadialBlocks S F) {p m : Medium} (hp : p ∈ S) (hm : m ∈ S)
    (sp : ContDiff ℝ ∞ p.n) (sm : ContDiff ℝ ∞ m.n)
    {N : ℝ} (hn : 0 < N) (hb : HalfBand p m N) :
    energyError p m / 2 ≤ ‖r.op p m (3/(2*N))‖ := by
  let h := 3/(2*N)
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨_,he⟩ := angular_energy (r.multiplier p hp m hm h hh)
  let w := fun t : ℝ => ‖r.ℓ (h*t)‖^2
  have eq : ‖r.op p m h‖^2 = ∫ ξ, w (angular ξ) * density p m ξ := by
    rw [he,← transfer]
    simp only [Nontrapping.density,norm_mul,mul_pow,w]
  have lowerInt := (parseval sp sm).1
  have hint : Integrable (fun ξ => w (angular ξ) * density p m ξ) := by
    have hi := (angular_energy (r.multiplier p hp m hm h hh)).1
    have hc := (MeasureTheory.integrable_comp chart _).mpr hi
    have hd := hc.comp_smul (show turn ≠ 0 by unfold turn; positivity)
    refine (hd.const_mul (turn^2)).congr ?_
    filter_upwards with ξ
    have ht : 0 < turn := by unfold turn; positivity
    simp only [Function.comp_apply, Nontrapping.density, mediumProfile, chart.symm_apply_apply,
      inv_smul_smul₀ ht.ne',chart.norm_map,norm_mul,norm_smul,Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le),mul_pow]
    unfold w angular density
    change turn^2 * (‖r.ℓ (h*(turn*‖ξ‖))‖^2 *
      ((turn⁻¹)^2 * ‖𝓕 (diff p m) ξ‖^2)) = ‖r.ℓ (h*‖turn • ξ‖)‖^2 * _
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    field_simp
  apply (sq_le_sq₀ (by exact div_nonneg (norm_nonneg _) (by norm_num)) (norm_nonneg _)).mp
  rw [eq,div_pow,show (2:ℝ)^2 = 4 by norm_num]
  have hs : MeasurableSet (shell N) :=
    ((isOpen_lt continuous_norm continuous_const |>.union
      (isOpen_lt continuous_const continuous_norm)).measurableSet).compl
  refine hb.trans ((setIntegral_mono_on lowerInt.integrableOn hint.integrableOn hs ?_).trans
    (setIntegral_le_integral hint (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))))
  intro ξ hx
  have ha : 2 * (N/(2*π))/3 ≤ ‖ξ‖ := le_of_not_gt fun he => hx (Or.inl he)
  have hu : ‖ξ‖ ≤ 4 * (N/(2*π))/3 := le_of_not_gt fun he => hx (Or.inr he)
  have hk : h * angular ξ ∈ Icc (1:ℝ) 2 := by
    unfold h angular
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
    constructor
    · refine le_trans (b:=3/(2*N)*(2*π*(2*(N/(2*π))/3))) ?_ ?_
      · exact le_of_eq (by field_simp)
      · gcongr
    · refine le_trans (b:=3/(2*N)*(2*π*(4*(N/(2*π))/3))) ?_ ?_
      · gcongr
      · exact le_of_eq (by field_simp <;> norm_num)
  simp [w,r.one _ hk]

def radialCost (r : RadialBlocks S F) :=
  r.C * (Real.sqrt (r.b-r.a) + ((1+r.C₁^2)^(1/8:ℝ)+1))

theorem radial_detection {Y : Type*} [NormedAddCommGroup Y] {M : Model Y} {ε T : ℝ}
    (r : RadialBlocks S F)
    (he : ∀ p ∈ S, ∀ m ∈ S, ContinuousOn (mismatch F p m) (Ioi 0)) :
    ∃ a b C N₀ : ℝ, 0 < a ∧ a < b ∧ 0 < C ∧
      ∀ x : Twins M ε T, x.val.1 ∈ S → x.val.2 ∈ S →
        ∀ N ≥ N₀, HalfBand x.val.1 x.val.2 N → blockAt F a b C x N := by
  have lim : Tendsto (fun N : ℝ => (3:ℝ)/(2*N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (lim.eventually (gt_mem_nhds (lt_min r.hh zero_lt_one))))
  have ha := r.ha
  have hab := r.hab
  have hc := r.hC
  refine ⟨2*r.a/3,2*r.b/3,radialCost r,N₀,by positivity,by linarith,?_,?_⟩
  · unfold radialCost; positivity
  intro x hp hm N hN half
  obtain ⟨hn,hu⟩ := h₀ N hN
  let h := 3/(2*N)
  have hh : 0 < h := by unfold h; positivity
  let e := mismatch F x.val.1 x.val.2
  let I := Icc (r.a/h) (r.b/h)
  let L := maximum e I
  have hcont : ContinuousOn e I :=
    (he _ hp _ hm).mono fun k hk => (div_pos ha hh).trans_le hk.1
  have bd := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have top (k : ℝ) (hk : k ∈ I) : 0 ≤ e k ∧ e k ≤ L :=
    ⟨mismatch_nonneg _ _ _ _,le_csSup bd (mem_image_of_mem e hk)⟩
  have hL : 0 ≤ L := by
    have t := top _ (left_mem_Icc.mpr (div_le_div_of_nonneg_right hab.le hh.le))
    exact t.1.trans t.2
  have hw := window_sup hh hab.le hL (r.integral _ hp _ hm _ _ (div_pos ha hh)) top
  have hs := x.property.1.1.1
  have ht := x.property.2.1.1
  have hd := (capture r hp hm hs ht hn half).trans
    (r.estimate _ hp _ hm h hh (lt_min_iff.mp hu).1)
  rw [transfer_quarter,transfer_negative] at hd
  have hq := quarter_error hs ht hh (lt_min_iff.mp hu).2.le r.C₁
  have hE : 0 ≤ energyError x.val.1 x.val.2 := norm_nonneg _
  unfold blockAt gap err
  rw [show 2*r.a/3*N = r.a/h by unfold h; field_simp <;> ring,
      show 2*r.b/3*N = r.b/h by unfold h; field_simp <;> ring]
  refine ⟨bd,hd.trans (add_le_add ?_ ?_)⟩
  · refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ r.C * Real.sqrt h)).trans ?_
    rw [show r.C * Real.sqrt h * (Real.sqrt (r.b-r.a) * L) =
      (r.C * Real.sqrt (r.b-r.a)) * Real.sqrt h * L by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hc.le)
      (Real.sqrt_nonneg _)) hL
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hq hc.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hc.le)
      (by positivity)) hE

end Helmholtz.Instability.Strip.Band
end
