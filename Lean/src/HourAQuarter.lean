import SharedPrior

/-!
Proposition 4.1, manuscript lines 1334–1349. All Fourier variables in this
file are angular. The spatial window is W = γ². The low-pass symbol is
already rescaled to have support in the ball of radius C₁.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Metric Filter LongChain
open scoped ComplexConjugate ContDiff

def qWeight (ξ : Plane) : ℝ := Real.sqrt (Wgt ξ)
def qMass (v : Signal) (ξ : Plane) : ℝ := (qWeight ξ * ‖ang v ξ‖)^2
def qNorm (v : Signal) : ℝ := Real.sqrt (∫ ξ, qMass v ξ)

theorem qWeight_one (ξ : Plane) : 1 ≤ qWeight ξ := by
  have hw := (weight_bounds (chart ξ)).1
  unfold qWeight Wgt
  apply Real.le_sqrt_of_sq_le
  rw [one_pow]
  apply Real.le_sqrt_of_sq_le
  rwa [one_pow]

theorem qWeight_pos (ξ : Plane) : 0 < qWeight ξ :=
  zero_lt_one.trans_le (qWeight_one ξ)

theorem qWeight_cont : Continuous qWeight := by
  unfold qWeight Wgt weight
  fun_prop

theorem qWeight_sq (ξ : Plane) : qWeight ξ ^ 2 = Wgt ξ :=
  Real.sq_sqrt (weight_pos ξ).le

theorem qWeight_four (ξ : Plane) : qWeight ξ ^ 4 = weight (chart ξ) := by
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,qWeight_sq,Wgt,
      Real.sq_sqrt (zero_le_one.trans (weight_bounds _).1)]

theorem qWeight_shift (x y : Plane) :
    qWeight x ≤ (2+‖x-y‖)*qWeight y := by
  have hx := (weight_bounds (chart x)).2.2
  have hy := (weight_bounds (chart y)).2.1
  rw [chart.norm_map] at hx hy
  have hu : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
  have hw := (weight_bounds (chart y)).1
  have ha : 1 ≤ 2+‖x-y‖ := by linarith [norm_nonneg (x-y)]
  have hp : (2+‖x-y‖) ≤ (2+‖x-y‖)^4 :=
    le_self_pow₀ ha (by decide)
  by_contra! h
  have ht := pow_lt_pow_left₀ h (show 0 ≤ (2+‖x-y‖)*qWeight y from
    mul_nonneg (by positivity) (qWeight_pos _).le) (show (4:ℕ) ≠ 0 by decide)
  rw [mul_pow,qWeight_four,qWeight_four] at ht
  have he : (2+‖x-y‖)*weight (chart y) ≤ (2+‖x-y‖)^4*weight (chart y) :=
    mul_le_mul_of_nonneg_right hp (zero_le_one.trans hw)
  nlinarith [mul_nonneg (norm_nonneg (x-y)) (sub_nonneg.mpr hw)]

theorem qMass_norm (v : Signal) (hi : Integrable (qMass v)) : ‖v‖ ≤ qNorm v := by
  obtain ⟨g,hg,he⟩ := angular_signal v
  rw [← he,qNorm]
  apply Real.le_sqrt_of_sq_le
  rw [signal_energy]
  refine integral_mono_ae ((Lp.memLp g).norm.integrable_sq) hi ?_
  filter_upwards [hg] with ξ hξ
  rw [hξ,qMass]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _)
    (qWeight_one _)) 2

/-- Exact frequency-space vector for the truncated prior, with the
closed-ball convention of the manuscript. -/
theorem bounded_quarter_vector (a b : Data.Medium) (R : ℝ) :
    ∃ f : Signal, ‖f‖ = quarterClosed (mediumProfile a b) R ∧
      ∀ᵐ ξ ∂(volume : Measure Plane), f ξ =
        if ‖ξ‖ ≤ R then (qWeight ξ:ℂ) * ang (contrast a b) ξ else 0 := by
  classical
  let F := mediumProfile a b
  let Z := closedBall (0 : ℂ) R
  let g := fun ξ : Plane => Z.indicator (fun z => (qWeight (chart.symm z):ℂ) * F z) (chart ξ)
  let d := Z.indicator (quarterDensity F)
  have hz : MeasurableSet Z := measurableSet_closedBall
  have hd : Integrable d := (integrable_indicator_iff hz).mpr
    (quarter_integrable (profile_continuous a b) R)
  have hc : Continuous F := profile_continuous a b
  have hm : Measurable g := by
    have h₁ : Continuous (fun z => (qWeight (chart.symm z):ℂ) * F z) :=
      (Complex.continuous_ofReal.comp (qWeight_cont.comp chart.symm.continuous)).mul hc
    exact (h₁.measurable.indicator hz).comp chart.continuous.measurable
  have he (ξ : Plane) : ‖g ξ‖^2 = d (chart ξ) := by
    by_cases h : chart ξ ∈ Z
    · simp only [g,d,Set.indicator_of_mem h,chart.symm_apply_apply,norm_mul,mul_pow,
        Complex.norm_of_nonneg (qWeight_pos ξ).le,qWeight_sq,Wgt,quarterDensity,density]
    · simp [g,d,Set.indicator_of_notMem h]
  have hi : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    exact ((MeasureTheory.integrable_comp chart d).mpr hd).congr
      (Eventually.of_forall fun ξ => (he ξ).symm)
  let f : Signal := hi.toLp g
  have hf : (f : Plane → ℂ) =ᵐ[volume] g := hi.coeFn_toLp
  refine ⟨f,?_,?_⟩
  · have ht : ‖f‖^2 = ∫ z in Z, quarterDensity F z := by
      rw [signal_energy,← integral_indicator hz,← MeasureTheory.integral_comp chart d]
      apply integral_congr_ae
      filter_upwards [hf] with ξ hξ
      rw [hξ]
      exact he ξ
    change ‖f‖ = Real.sqrt (∫ z in Z, quarterDensity F z)
    rw [← ht,Real.sqrt_sq (norm_nonneg _)]
  · filter_upwards [hf,profile_rep a b] with ξ hξ hrep
    change mediumProfile a b (chart ξ) = ang (contrast a b) ξ at hrep
    rw [hξ,← hrep]
    simp only [g,F,Set.indicator,Z,mem_closedBall,dist_zero_right,chart.norm_map,
      chart.symm_apply_apply]

/-- A Schur test producing a square-integrable output from a measurable
representative. No a priori regularity of the output is needed. -/
theorem schur_output (K : Plane → Plane → ℂ) (hK : Continuous (Function.uncurry K))
    (P : Plane → ℝ) (hi : Integrable P) (hP : ∀ x y, ‖K x y‖ ≤ P (x-y))
    {B : ℝ} (hB : 0 < B) (hm : (∫ x, P x) ≤ B) (f : Signal)
    (g : Plane → ℂ) (hg : Measurable g)
    (rep : ∀ᵐ x ∂(volume : Measure Plane), g x = ∫ y, K x y * f y) :
    Integrable (fun x => ‖g x‖^2) ∧ Real.sqrt (∫ x, ‖g x‖^2) ≤ B * ‖f‖ := by
  have col (y : Plane) : Integrable (fun x => ‖K x y‖) ∧ (∫ x, ‖K x y‖) ≤ B := by
    have hc : Continuous (fun x => K x y) := hK.comp (continuous_id.prodMk continuous_const)
    have h := (hi.comp_sub_right y).mono_nonneg hc.norm.aestronglyMeasurable
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun x => hP x y)
    exact ⟨h, (integral_mono h (hi.comp_sub_right y) (fun x => hP x y)).trans
      ((integral_sub_right_eq_self (μ := volume) P y).trans_le hm)⟩
  have hw := weighted_kernel_integrable K f hK.measurable (Eventually.of_forall col)
  have hgi : Integrable (fun x => ‖g x‖^2) := by
    refine (hw.integral_prod_left.const_mul B).mono_nonneg
      (hg.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [rep, hw.prod_right_ae] with x hx hw'
    have hc : Continuous (fun y => K x y) := hK.comp (continuous_const.prodMk continuous_id)
    have hr := (hi.comp_sub_left x).mono_nonneg hc.norm.aestronglyMeasurable
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall (hP x))
    have hb := (integral_mono hr (hi.comp_sub_left x) (hP x)).trans
      ((integral_sub_left_eq_self P volume x).trans_le hm)
    change Integrable (fun y => ‖K x y‖ * ‖f y‖ ^ 2) at hw'
    rw [hx]
    refine row_bound hB (K x) f hr hb ?_ hw'
    refine (hr.add hw').mono'
      (hc.aestronglyMeasurable.mul (Lp.stronglyMeasurable f).aestronglyMeasurable) ?_
    filter_upwards with y
    change ‖K x y * f y‖ ≤ ‖K x y‖ + ‖K x y‖ * ‖f y‖ ^ 2
    rw [norm_mul]
    have hh : ‖f y‖ ≤ 1 + ‖f y‖ ^ 2 := by nlinarith [sq_nonneg (‖f y‖-1)]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hh (norm_nonneg (K x y))
  have hp := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr hgi
  let z : Signal := hp.toLp g
  have hz : (z : Plane → ℂ) =ᵐ[volume] g := hp.coeFn_toLp
  have he : ‖z‖^2 = ∫ x, ‖g x‖^2 := by
    rw [signal_energy]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [hx]
  refine ⟨hgi,?_⟩
  rw [← he,Real.sqrt_sq (norm_nonneg _)]
  exact difference_schur K hK P hi hP hB hm f z (hz.trans rep)

/-- Uniform loss of multiplication by W on H^(1/4) after a low-pass.
The scaled cutoff never enters the Schur mass. -/
theorem projected_quarter {L : ℝ → Op} {β : Plane → ℂ} {C₁ : ℝ}
    (hL : SymbolOf L β) (hc : Continuous β)
    (hb : ∀ ξ, ‖β ξ‖ ≤ 1) (hs : ∀ ξ, C₁ < ‖ξ‖ → β ξ = 0)
    (W : Plane → ℂ) (hw : ContDiff ℝ ∞ W)
    (hout : ∀ x : Plane, 5/4 ≤ ‖x‖ → W x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : Data.Medium, ∀ h : ℝ, 0 < h → ∀ v : Signal,
      (∀ᵐ z ∂(volume : Measure Plane), v z = W z * L h (contrast a b) z) →
      Integrable (qMass v) ∧ qNorm v ≤ C * quarterClosed (mediumProfile a b) (C₁/h) := by
  obtain ⟨Γ,hΓ⟩ := window_spectrum W hw hout
  let P := fun z : Plane => (2+‖z‖)*‖Γ z‖
  have hi : Integrable P := by
    have ht := (Γ.integrable_pow_mul volume 0).const_mul (2:ℝ)
    simpa only [P,pow_zero,pow_one,one_mul,add_mul,Pi.add_def] using! ht.add (Γ.integrable_pow_mul volume 1)
  let C := (∫ z, P z) + 1
  have hC : 0 < C :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun z => by unfold P; positivity) zero_lt_one
  refine ⟨C,hC,?_⟩
  intro a b h hh v hv
  obtain ⟨f,hf,hf'⟩ := bounded_quarter_vector a b (C₁/h)
  let K := fun x y : Plane => (qWeight x:ℂ) * Γ (x-y) * β (h • y) / (qWeight y:ℂ)
  have hn (y : Plane) : (qWeight y:ℂ) ≠ 0 := by exact_mod_cast (qWeight_pos y).ne'
  have hk : Continuous (Function.uncurry K) := by
    have hq := qWeight_cont
    have hΓ' := Γ.continuous
    unfold Function.uncurry K
    exact Continuous.div (by fun_prop) (by fun_prop) (fun p => hn p.2)
  have hp (x y : Plane) : ‖K x y‖ ≤ P (x-y) := by
    unfold K
    rw [norm_div,norm_mul,norm_mul,Complex.norm_of_nonneg (qWeight_pos _).le,
      Complex.norm_of_nonneg (qWeight_pos _).le,div_le_iff₀ (qWeight_pos _)]
    refine (mul_le_of_le_one_right (mul_nonneg (qWeight_pos _).le (norm_nonneg _))
      (hb _)).trans ?_
    exact (mul_le_mul_of_nonneg_right (qWeight_shift x y) (norm_nonneg _)).trans_eq
      (by unfold P; ring)
  let g := fun ξ => (qWeight ξ:ℂ) * ang v ξ
  have hg : Measurable g :=
    (Complex.continuous_ofReal.comp qWeight_cont).measurable.mul
      ((show Measurable (fun _ : Plane => turn⁻¹) from measurable_const).smul
        ((Lp.stronglyMeasurable (FT v)).measurable.comp
          ((show Measurable (fun _ : Plane => turn⁻¹) from measurable_const).smul measurable_id)))
  have hr : ∀ᵐ x ∂(volume : Measure Plane), g x = ∫ y, K x y * f y := by
    filter_upwards [window_product W hw hout Γ hΓ _ v hv] with x hx
    unfold g
    rw [hx,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [angular_action hL hh (contrast a b),hf'] with y hy hy'
    rw [hy,hy']
    unfold K
    split_ifs with ht
    · field_simp [hn y] <;> ring
    · have h₁ : C₁ < ‖h • y‖ := by
        rw [norm_smul,Real.norm_of_nonneg hh.le,mul_comm]
        exact (div_lt_iff₀ hh).mp (lt_of_not_ge ht)
      simp [hs _ h₁]
  have he : (fun ξ => ‖g ξ‖^2) = qMass v := by
    funext ξ
    unfold g
    rw [qMass,norm_mul,Complex.norm_of_nonneg (qWeight_pos _).le]
  have hm := schur_output K hk P hi hp hC (le_add_of_nonneg_right zero_le_one) f g hg hr
  change Integrable (fun ξ => ‖g ξ‖^2) ∧ Real.sqrt (∫ ξ, ‖g ξ‖^2) ≤ C * ‖f‖ at hm
  rw [he,hf] at hm
  exact hm

/-- Multiplication by a bounded smooth spatial cutoff yields a genuine
L² vector. The real-valued condition is postponed to the symmetry lemma. -/
theorem cut_signal {W : Plane → ℂ} (hw : Continuous W) (hb : ∀ z, ‖W z‖ ≤ 1)
    (u : Signal) :
    ∃ v : Signal, ∀ᵐ z ∂(volume : Measure Plane), v z = W z * u z := by
  let g := fun z => W z * u z
  have hg : Measurable g := hw.measurable.mul (Lp.stronglyMeasurable u).measurable
  have hm : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
    refine ((Lp.memLp u).norm.integrable_sq).mono_nonneg
      (hg.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards with z
    unfold g
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hb z)) 2
  exact ⟨hm.toLp g,hm.coeFn_toLp⟩

end Helmholtz.Nontrapping.ShellGain
end
