import Helmholtz.Interfaces

/-!
Paper: Lemma 5.5, lines 1629–1685. Classification C.
All compactness below is with respect to the fixed Lebesgue measure on
the frequency plane. An H⁻¹ distribution is encoded by its L² Fourier
representative after multiplication by ⟨2πξ⟩⁻¹. Thus convergence of the
objects being paired is strong in H⁻¹; no compactness in H⁻¹/² is used.
-/

noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data Set MeasureTheory Filter FourierTransform Metric
open scoped Topology ContDiff

def Supported (v : Contrast) : Prop :=
  ∀ᵐ x ∂(volume : Measure Plane), 1 ≤ ‖x‖ → v x = 0

def freq (v : Contrast) : State := 𝓕 (Complex.ofRealCLM.compLp v : State)

def weight (ξ : Plane) := Real.sqrt (1 + (2 * Real.pi * ‖ξ‖)^2)

theorem weight_one (ξ : Plane) : 1 ≤ weight ξ :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem weight_large (ξ : Plane) : ‖ξ‖ ≤ weight ξ := by
  have h : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  refine h.trans ?_
  unfold weight
  exact (Real.le_sqrt_of_sq_le (by linarith : (2 * Real.pi * ‖ξ‖)^2 ≤ 1 + (2 * Real.pi * ‖ξ‖)^2))

def divide (v : Contrast) (w : Plane → ℝ) (ξ : Plane) :=
  (w ξ)⁻¹ • (freq v) ξ

theorem divide_mem (v : Contrast) {w : Plane → ℝ} (hw : Continuous w) (h : ∀ ξ, 1 ≤ w ξ) :
    MemLp (divide v w) 2 volume := by
  have hi : Measurable (fun ξ : Plane => (w ξ)⁻¹) := hw.measurable.inv
  have hf := (Lp.stronglyMeasurable (freq v)).measurable
  refine (Lp.memLp (freq v)).of_le (hi.smul hf).aestronglyMeasurable ?_
  filter_upwards with ξ
  have h₀ : 0 < w ξ := zero_lt_one.trans_le (h ξ)
  rw [divide, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h₀)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (h ξ))

theorem weight_continuous : Continuous weight := by unfold weight; fun_prop

def down (v : Contrast) : State :=
  (divide_mem v weight_continuous weight_one).toLp _

def half (v : Contrast) : State :=
  (divide_mem v weight_continuous.sqrt
    (fun ξ => Real.one_le_sqrt.mpr (weight_one ξ))).toLp _

theorem down_ae (v : Contrast) : ⇑(down v) =ᵐ[volume] divide v weight :=
  (divide_mem v weight_continuous weight_one).coeFn_toLp

theorem half_ae (v : Contrast) :
    ⇑(half v) =ᵐ[volume] divide v (fun ξ => Real.sqrt (weight ξ)) :=
  (divide_mem v weight_continuous.sqrt
    (fun ξ => Real.one_le_sqrt.mpr (weight_one ξ))).coeFn_toLp

theorem energy (f : State) : ‖f‖^2 = ∫ ξ, ‖f ξ‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) f f

/-- The exact H⁻¹/² norm in Interfaces, including the factor 2π. -/
theorem half_norm (v : Contrast) : ‖half v‖ = negativeHalf v := by
  have h : ‖half v‖^2 = ∫ ξ, halfDensity v ξ := by
    rw [energy]
    apply integral_congr_ae
    filter_upwards [half_ae v] with ξ hξ
    have hw := zero_le_one.trans (weight_one ξ)
    rw [hξ,divide,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hw]
    change (weight ξ)⁻¹ * ‖freq v ξ‖^2 = ‖freq v ξ‖^2 / weight ξ
    rw [div_eq_mul_inv,mul_comm]
  rw [negativeHalf, ← h, Real.sqrt_sq (norm_nonneg _)]

theorem down_energy (v : Contrast) :
    ∀ᵐ ξ ∂(volume : Measure Plane), weight ξ * ‖down v ξ‖^2 = ‖half v ξ‖^2 := by
  filter_upwards [down_ae v,half_ae v] with ξ hd hh
  have hw := zero_lt_one.trans_le (weight_one ξ)
  rw [hd,hh,divide,divide,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,inv_pow,inv_pow,Real.sq_sqrt hw.le]
  field_simp

/-- A local Fourier evaluation after a fixed smooth cutoff. In the application
the functional is the weighted Fourier transform of the cutoff plane wave.
Its continuity is in the H¹/² norm of the test, not a pointwise assumption
on an arbitrary representative of an L² class. This identity is still an input. -/
abbrev Probe := State →L[ℝ] ℂ

def CutoffTests (E : Plane → Probe) : Prop :=
  Continuous E ∧ ∀ v : Contrast, Supported v →
    ∀ᵐ ξ ∂(volume : Measure Plane), down v ξ = E ξ (half v)

def Window (E : Plane → Probe) : Set State :=
  {u | ∃ f : State, ‖f‖ ≤ 1 ∧ ∀ᵐ ξ ∂(volume : Measure Plane),
    u ξ = E ξ f ∧ weight ξ * ‖u ξ‖^2 = ‖f ξ‖^2}

def unit (v : Contrast) := (negativeHalf v)⁻¹ • down v

theorem unit_mem {E : Plane → Probe} (he : CutoffTests E)
    {v : Contrast} (hs : Supported v) (hp : 0 < negativeHalf v) : unit v ∈ Window E := by
  let a := (negativeHalf v)⁻¹
  refine ⟨a • half v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),half_norm]
    exact (inv_mul_cancel₀ hp.ne').le
  · filter_upwards [Lp.coeFn_smul a (down v),Lp.coeFn_smul a (half v),
      he.2 v hs, down_energy v] with ξ hd hh hx hy
    change (a • down v : State) ξ = _ ∧ weight ξ * ‖(a • down v : State) ξ‖^2 = _
    simp only [hd,hh,Pi.smul_apply, map_smul, norm_smul,mul_pow]
    constructor
    · rw [hx]
    · rw [mul_left_comm,hy]

/-- Four times the H⁻¹/² energy budget divided by R controls the high tail.
The ball term uses the actual volume and no unknown normalization. -/
theorem distance_bound {u v f g : State} {δ R : ℝ} (hR : 0 < R)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hu : ∀ᵐ ξ ∂(volume : Measure Plane), weight ξ * ‖u ξ‖^2 = ‖f ξ‖^2)
    (hv : ∀ᵐ ξ ∂(volume : Measure Plane), weight ξ * ‖v ξ‖^2 = ‖g ξ‖^2)
    (hsmall : ∀ᵐ ξ ∂(volume : Measure Plane),
      ξ ∈ closedBall (0:Plane) R → ‖u ξ - v ξ‖ ≤ δ) :
    dist u v ^ 2 ≤ volume.real (closedBall (0:Plane) R) * δ^2 + 4/R := by
  let B := closedBall (0:Plane) R
  let A := B.indicator (fun _ => δ^2)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hA : Integrable A volume :=
    (integrable_indicator_iff hB).2 (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hF : Integrable (fun ξ => ‖f ξ‖^2) := (Lp.memLp f).norm.integrable_sq
  have hG : Integrable (fun ξ => ‖g ξ‖^2) := (Lp.memLp g).norm.integrable_sq
  have hi := ((hF.add hG).const_mul (2/R))
  rw [dist_eq_norm, energy]
  refine (integral_mono_ae (Lp.memLp (u-v)).norm.integrable_sq (hA.add hi) ?_).trans ?_
  · filter_upwards [hu,hv,hsmall,Lp.coeFn_sub u v] with ξ hu' hv' hs he
    rw [he,Pi.sub_apply]
    change ‖u ξ-v ξ‖^2 ≤ A ξ + 2/R * (‖f ξ‖^2 + ‖g ξ‖^2)
    by_cases hξ : ξ ∈ B
    · rw [show A ξ = δ^2 from indicator_of_mem hξ _]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hs hξ) 2).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [show A ξ = 0 from indicator_of_notMem hξ _, zero_add, div_mul_eq_mul_div,
        le_div_iff₀ hR, ← hu', ← hv']
      have hr : R ≤ weight ξ := by
        apply le_trans _ (weight_large ξ)
        simp only [B,mem_closedBall,dist_zero_right,not_le] at hξ
        exact hξ.le
      have ht : ‖u ξ-v ξ‖^2 ≤ 2 * (‖u ξ‖^2 + ‖v ξ‖^2) := by
        have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u ξ) (v ξ)) 2
        nlinarith only [h,sq_nonneg (‖u ξ‖-‖v ξ‖)]
      nlinarith only [mul_le_mul ht hr hR.le (by positivity)]
  · rw [integral_add' hA hi]
    change (∫ ξ, A ξ) + (∫ ξ, 2/R * (‖f ξ‖^2 + ‖g ξ‖^2)) ≤ _
    rw [show (∫ ξ, A ξ) = volume.real B * δ^2 by
          unfold A; rw [integral_indicator_const _ hB, smul_eq_mul],
      integral_const_mul, integral_add hF hG, ← energy, ← energy]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ 2/R * (1^2 + 1^2) := by gcongr
      _ = 4/R := by ring


/-- A finite grid of test functionals and a finite grid of possible values
suffice for every unit vector. The grids are independent of the medium. -/
theorem finite_samples {E : Plane → Probe} (he : Continuous E)
    {R δ : ℝ} (hd : 0 < δ) :
    ∃ (β : Type) (_ : Fintype β) (tag : Window E → β),
      ∀ u v, tag u = tag v → ∀ᵐ ξ ∂(volume : Measure Plane),
        ξ ∈ closedBall (0 : Plane) R → ‖u.val ξ - v.val ξ‖ ≤ δ := by
  classical
  let K := E '' closedBall (0:Plane) R
  have hK : IsCompact K := (isCompact_closedBall _ _).image he
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (continuous_id : Continuous (id : Probe → Probe)).continuousOn
  have hd' : 0 < δ/4 := by positivity
  obtain ⟨T,hT,ft,cover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded _ hd'
  obtain ⟨V,_,fv,bins⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0:ℂ) M).totallyBounded _ hd'
  letI := ft.fintype
  letI := fv.fintype
  choose f hf hs using fun u : Window E => u.property
  have hp (u : Window E) (i : T) : ∃ b : V, dist (i.val (f u)) b.val < δ/4 := by
    have hq : i.val (f u) ∈ closedBall (0:ℂ) M := by
      rw [mem_closedBall, dist_zero_right]
      refine (i.val.le_opNorm _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _) (hf u)).trans (hM _ (hT i.property))
    obtain ⟨b,hb⟩ := mem_iUnion.mp (bins hq)
    obtain ⟨hb',distb⟩ := mem_iUnion.mp hb
    exact ⟨⟨b,hb'⟩,distb⟩
  choose tag htag using hp
  refine ⟨T → V, inferInstance, tag, ?_⟩
  intro u v huv
  filter_upwards [hs u,hs v] with ξ hu hv
  intro hξ
  obtain ⟨a,ha⟩ := mem_iUnion.mp (cover (mem_image_of_mem E hξ))
  obtain ⟨ha',hdist⟩ := mem_iUnion.mp ha
  let i : T := ⟨a,ha'⟩
  have near (w : Window E) : dist (E ξ (f w)) (tag w i).val ≤ δ/2 := by
    have hn : ‖E ξ - i.val‖ < δ/4 := by rw [← dist_eq_norm]; exact hdist
    have h₁ : dist (E ξ (f w)) (i.val (f w)) ≤ δ/4 := by
      rw [dist_eq_norm, ← ContinuousLinearMap.sub_apply]
      exact ((E ξ - i.val).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hf w)).trans hn.le)
    have h₂ := htag w i
    linarith only [h₁,h₂, dist_triangle (E ξ (f w)) (i.val (f w)) (tag w i).val]
  rw [hu.1, hv.1, ← dist_eq_norm]
  have hnear := near u
  rw [huv] at hnear
  linarith only [hnear, near v, dist_triangle_right (E ξ (f u)) (E ξ (f v)) (tag v i).val]

/-- Lines 1667–1669. Compactness in the actual Fourier H⁻¹ coordinate.
The finite low-frequency windows do not depend on the selected sequence. -/
theorem compact_window {E : Plane → Probe} (he : Continuous E) :
    IsCompact (closure (Window E)) := by
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  let R := 16/ε^2
  let V := volume.real (closedBall (0 : Plane) R)
  have hR : 0 < R := by unfold R; positivity
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let δ := ε / (2 * Real.sqrt (V+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : V*δ^2 + 4/R < ε^2 := by
    have h₁ : (V+1)*δ^2 = ε^2/4 := by
      unfold δ
      rw [div_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ V+1)]
      field_simp
      <;> ring
    have h₂ : 4/R = ε^2/4 := by unfold R; field_simp <;> ring
    nlinarith [sq_pos_of_pos hε]
  obtain ⟨β,fb,tag,h⟩ := finite_samples (R := R) he hd
  refine ⟨β,fb,tag,?_⟩
  intro u v heq
  obtain ⟨f,hf,hu⟩ := u.property
  obtain ⟨g,hg,hv⟩ := v.property
  have hm := distance_bound (u := u.val) (v := v.val) hR hf hg
    (hu.mono (fun _ h => h.2)) (hv.mono (fun _ h => h.2)) (h u v heq)
  by_contra! hn
  exact (not_le_of_gt (hm.trans_lt hδ)) (pow_le_pow_left₀ hε.le hn 2)

def Limits := closure {u : State | ∃ v : Contrast, Supported v ∧
    0 < negativeHalf v ∧ unit v = u}

theorem compact_limits {E : Plane → Probe} (he : CutoffTests E) : IsCompact Limits := by
  apply (compact_window he.1).of_isClosed_subset isClosed_closure
  apply closure_mono
  rintro _ ⟨v,hv,hp,rfl⟩
  exact unit_mem he hv hp


/-- Lines 1659–1666. With Mathlib frequencies the multiplier of |x|⁻¹
is |ξ|⁻¹. Integrability at ξ = 0 is an explicit obligation. -/
def riesz (v : Contrast) (ξ : Plane) := ‖freq v ξ‖^2 / ‖ξ‖

theorem riesz_lower (v : Contrast) (hi : Integrable (riesz v) volume) :
    negativeHalf v ^ 2 ≤ ∫ ξ, riesz v ξ := by
  rw [← half_norm, energy]
  refine integral_mono_ae (Lp.memLp (half v)).norm.integrable_sq hi ?_
  have hn : ∀ᵐ ξ ∂(volume : Measure Plane), ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [half_ae v, hn] with ξ hξ hne
  rw [hξ,divide,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (zero_le_one.trans (weight_one ξ)),mul_comm,← div_eq_mul_inv]
  exact div_le_div₀ (sq_nonneg _) le_rfl (norm_pos_iff.mpr hne) (weight_large ξ)

theorem compact_estimate {v w : Contrast} {L B R Y : ℝ}
    (hl : 0 ≤ L) (hb : 0 ≤ B) (hi : Integrable (riesz w) volume)
    (hm : negativeHalf v ≤ L * negativeHalf w)
    (hn : Y^2 = 2 * (∫ ξ, riesz w ξ) + R)
    (hr : |R| ≤ B * ‖down v‖^2) :
    negativeHalf v ^ 2 ≤ (L^2+1)*(B+1) * (Y^2 + ‖down v‖^2) := by
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
  rw [mul_pow] at h₁
  have h₂ : negativeHalf w ^ 2 ≤ (B+1) * (Y^2 + ‖down v‖^2) := by
    nlinarith only [riesz_lower w hi, hn, (abs_le.mp hr).1,
      sq_nonneg Y, sq_nonneg (negativeHalf w), sq_nonneg ‖down v‖,
      mul_nonneg hb (sq_nonneg Y)]
  rw [mul_assoc (L^2+1)]
  exact h₁.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) h₂
    (sq_nonneg _) (by positivity))

/-- Smooth real tests are represented by the same L² class passed to J. -/
abbrev Test (r : ℝ) := {v : Contrast // ∃ f : Plane → ℝ,
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ ball (0:Plane) r ∧
  (v : Plane → ℝ) =ᵐ[volume] f}

def enlarge {r : ℝ} (hr : 1 < r) (u : Test 1) : Test r :=
  ⟨u.val, by
    obtain ⟨f,hf,hc,hs,he⟩ := u.property
    exact ⟨f,hf,hc,hs.trans (ball_subset_ball hr.le),he⟩⟩

def InHOne (v : Contrast) : Prop :=
  Integrable (fun ξ => (weight ξ)^2 * ‖freq v ξ‖^2) volume

abbrev InData (b : ℝ) := Lp ℝ 2 (incomingMeasure b)
def boundaryMeasure (b : ℝ) : Measure (ℝ × ℝ) :=
  let L := 2*Real.pi*b
  volume.restrict (Ico 0 L ×ˢ Ico 0 L)
abbrev OutData (b : ℝ) := Lp ℝ 2 (boundaryMeasure b)

/-- Lines 1678–1684. A closed graph at zero from integration by parts
against a dense set of off-glancing tests. The constants need not be
uniform across the test functions. -/
theorem derivative_zero {b : ℝ} {D : Test 1 → OutData b} {J : Contrast → InData b}
    (hadj : ∃ V : Set (OutData b), Dense V ∧ ∀ g ∈ V, ∃ h : InData b, ∀ i : Test 1,
      inner ℝ (D i) g = inner ℝ (J i.val) h)
    {i : ℕ → Test 1} {d : OutData b}
    (hj : Tendsto (fun k => J (i k).val) atTop (𝓝 0))
    (hd : Tendsto (fun k => D (i k)) atTop (𝓝 d)) : d = 0 := by
  obtain ⟨V,hV,h⟩ := hadj
  apply hV.eq_zero_of_inner_left ℝ
  intro g hg
  obtain ⟨f,hf⟩ := h g hg
  have ht : Tendsto (fun k => inner ℝ (D (i k)) g) atTop (𝓝 (inner ℝ d g)) :=
    hd.inner tendsto_const_nhds
  have hu : Tendsto (fun k => inner ℝ (J (i k).val) f) atTop (𝓝 (inner ℝ (0:InData b) f)) :=
    hj.inner tendsto_const_nhds
  simp_rw [hf] at ht
  rw [tendsto_nhds_unique ht hu, inner_zero_left]

/-- The linear estimate only has to hold on small smooth perturbations of
one fixed limit metric. It is applied after the normal equation has
supplied H¹ regularity. D denotes ∂ₛJ in endpoint coordinates. -/
theorem limit_zero {b r : ℝ} (hr : 1 < r)
    (J : Contrast → InData b) (N : Test r → State) (D : Test 1 → OutData b)
    (hpair : ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N i) = inner ℝ (J v) (J i.val))
    (hreg : ∀ z ∈ Limits, (∀ i, inner ℝ z (N i) = 0) →
      ∃ v : Contrast, Supported v ∧ down v = z ∧ InHOne v)
    (hdens : ∀ v : Contrast, Supported v → InHOne v →
      ∃ (i : ℕ → Test 1) (d : OutData b),
        Tendsto (fun k => (i k).val) atTop (𝓝 v) ∧
        Tendsto (fun k => J (i k).val) atTop (𝓝 (J v)) ∧
        Tendsto (fun k => D (i k)) atTop (𝓝 d))
    (hadj : ∃ V : Set (OutData b), Dense V ∧ ∀ g ∈ V, ∃ h : InData b, ∀ i : Test 1,
      inner ℝ (D i) g = inner ℝ (J i.val) h)
    (hlin : ∃ L : ℝ, ∀ i : Test 1, ‖i.val‖^2 ≤ L * ‖D i‖^2)
    {z : State} (hz : z ∈ Limits) (hzero : ∀ i, inner ℝ z (N i) = 0) :
    ‖z‖ = 0 := by
  obtain ⟨v,hv,rfl,hv'⟩ := hreg z hz hzero
  obtain ⟨i,d,hi,hj,hd⟩ := hdens v hv hv'
  have hvanish (k : ℕ) : inner ℝ (J v) (J (i k).val) = 0 :=
    (hpair v hv (enlarge hr (i k))).symm.trans (hzero _)
  have hj' : J v = 0 := by
    have h₁ : Tendsto (fun k => inner ℝ (J v) (J (i k).val)) atTop
        (𝓝 (inner ℝ (J v) (J v))) := tendsto_const_nhds.inner hj
    simp_rw [hvanish] at h₁
    have ht : inner ℝ (J v) (J v) = 0 := tendsto_nhds_unique h₁ tendsto_const_nhds
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp ht
  rw [hj'] at hj
  have hd' := derivative_zero (J := J) (D := D) hadj (i := i) hj hd
  obtain ⟨L,hL⟩ := hlin
  have hbound : ‖v‖^2 ≤ L * ‖d‖^2 :=
    le_of_tendsto_of_tendsto (hi.norm.pow 2) ((hd.norm.pow 2).const_mul L)
      (Eventually.of_forall fun k => hL (i k))
  rw [hd', norm_zero] at hbound
  have hv₀ : v = 0 := norm_eq_zero.mp (by nlinarith)
  rw [hv₀]
  have hz : down 0 = 0 := by
    apply Lp.ext
    filter_upwards [down_ae 0, Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with ξ hx hξ
    have h₀ : freq 0 = 0 := by
      unfold freq
      rw [show (Complex.ofRealCLM.compLp (0 : Contrast) : State) = 0 from
          map_zero (Complex.ofRealCLM.compLpL 2 volume)]
      exact map_zero (Lp.fourierTransformₗᵢ Plane ℂ)
    rw [hx,hξ,divide,h₀,hξ,Pi.zero_apply,smul_zero]
  rw [hz,norm_zero]


/-- Lines 1667–1672. Uniform compactness for moving metrics. The parameter
A represents the C⁴ closure, F its projection to media, N the Fourier
H¹ test representatives of the localized normal operators. The tests
live on a larger disk of radius r. No scalar convergence, extraction
operation or injectivity of the limiting normal operator is supplied. -/
theorem uniform_ray_bound {S : Set Medium} (hne : S.Nonempty) {r b : ℝ}
    (hr : 1 < r) (_hrb : r < b)
    {A : Type*} [MetricSpace A] [CompactSpace A] (F : A → Medium)
    (cover : S ⊆ range F)
    (J : Medium → Contrast → InData b) (N : A → Test r → State)
    (D : A → Test 1 → OutData b) {E : Plane → Probe} (he : CutoffTests E)
    {L B : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ B)
    (hnormal : ∀ n ∈ S, ∀ v : Contrast, Supported v → ∃ w : Contrast, ∃ R : ℝ,
      (∀ᵐ x ∂(volume : Measure Plane), w x = (Real.sqrt (Real.sqrt (n.n x)))⁻¹ * v x) ∧
      Integrable (riesz w) volume ∧ negativeHalf v ≤ L * negativeHalf w ∧
      ‖J n v‖^2 = 2 * (∫ ξ, riesz w ξ) + R ∧ |R| ≤ B * ‖down v‖^2)
    (hcont : ∀ i : Test r, Continuous (fun a => N a i))
    (hforw : ∀ i : Test r, Continuous (fun a => J (F a) i.val))
    (hpair : ∀ a, ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N a i) = inner ℝ (J (F a) v) (J (F a) i.val))
    (hreg : ∀ a, ∀ z ∈ Limits, (∀ i, inner ℝ z (N a i) = 0) →
      ∃ v : Contrast, Supported v ∧ down v = z ∧ InHOne v)
    (hdens : ∀ a, ∀ v : Contrast, Supported v → InHOne v →
      ∃ (i : ℕ → Test 1) (d : OutData b),
        Tendsto (fun k => (i k).val) atTop (𝓝 v) ∧
        Tendsto (fun k => J (F a) (i k).val) atTop (𝓝 (J (F a) v)) ∧
        Tendsto (fun k => D a (i k)) atTop (𝓝 d))
    (hadj : ∀ a, ∃ V : Set (OutData b), Dense V ∧ ∀ g ∈ V, ∃ h : InData b,
      ∀ i : Test 1, inner ℝ (D a i) g = inner ℝ (J (F a) i.val) h)
    (hlin : ∀ a, ∃ M : ℝ, ∀ i : Test 1, ‖i.val‖^2 ≤ M * ‖D a i‖^2) :
    RayBound S (incomingMeasure b) J negativeHalf := by
  let lift : S → A := fun n => Classical.choose (cover n.property)
  have F_lift (n : S) : F (lift n) = n.val := Classical.choose_spec (cover n.property)
  let param : RaySample S → A := fun x => lift ⟨x.val.1,x.property.1⟩
  have p_eq (x : RaySample S) : F (param x) = x.val.1 := F_lift _
  let P := fun (x : RaySample S) (i : Test r) => inner ℝ (down x.val.2) (N (param x) i)
  let Q := fun (z : A × Limits) (i : Test r) => inner ℝ z.2.val (N z.1 i)
  letI : CompactSpace Limits := isCompact_iff_compactSpace.mp (compact_limits he)
  refine ray_bound_of_compactness J (fun x => ‖down x.val.2‖) (fun z => ‖z.2.val‖)
    P Q (C := (L^2+1)*(B+1)) (by positivity) ?_ ?_ ?_ ?_
  · intro x
    obtain ⟨w,R,_,hi,hm,hn,hR⟩ := hnormal x.val.1 x.property.1 x.val.2 x.property.2
    exact compact_estimate hl hb hi hm hn hR
  · intro i
    obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn (hforw i).continuousOn
    obtain ⟨n,hn⟩ := hne
    obtain ⟨a,_⟩ := cover hn
    have hK₀ := (norm_nonneg _).trans (hK a (mem_univ _))
    refine ⟨K,hK₀,?_⟩
    intro x
    unfold P
    rw [hpair (param x) _ x.property.2 i, ← p_eq x]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hK (param x) (mem_univ _)) (norm_nonneg _)
  · intro x hp
    let seq : ℕ → A × Limits := fun j =>
      (param (x j), ⟨unit (x j).val.2, subset_closure
        (show ∃ v : Contrast, Supported v ∧ 0 < negativeHalf v ∧ unit v = unit (x j).val.2
          from ⟨_, (x j).property.2, hp j, rfl⟩)⟩)
    obtain ⟨z,s,hs,hlim⟩ := CompactSpace.tendsto_subseq seq
    have hv : Tendsto (fun j => unit (x (s j)).val.2) atTop (𝓝 z.2.val) :=
      ((show Continuous (fun p : A × Limits => p.2.val) from
        continuous_subtype_val.comp continuous_snd).tendsto z).comp hlim
    have ha : Tendsto (fun j => param (x (s j))) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hlim
    refine ⟨s,z,hs,?_,?_⟩
    · refine hv.norm.congr' (Eventually.of_forall ?_)
      intro j
      dsimp only
      rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp _)),
        div_eq_mul_inv,mul_comm]
    · intro i
      have ht : Tendsto (fun j => inner ℝ (unit (x (s j)).val.2) (N (param (x (s j))) i))
          atTop (𝓝 (Q z i)) := hv.inner (((hcont i).tendsto _).comp ha)
      refine ht.congr' (Eventually.of_forall ?_)
      intro j
      simp only [P,unit,real_inner_smul_left,div_eq_mul_inv,mul_comm]
  · intro z h
    exact limit_zero hr (J (F z.1)) (N z.1) (D z.1) (hpair z.1) (hreg z.1)
      (hdens z.1) (hadj z.1) (hlin z.1) z.2.property h

#print axioms weight_one
#print axioms weight_large
#print axioms divide_mem
#print axioms weight_continuous
#print axioms down_ae
#print axioms half_ae
#print axioms energy
#print axioms half_norm
#print axioms down_energy
#print axioms unit_mem
#print axioms distance_bound
#print axioms finite_samples
#print axioms compact_window
#print axioms compact_limits
#print axioms riesz_lower
#print axioms compact_estimate
#print axioms derivative_zero
#print axioms limit_zero
#print axioms uniform_ray_bound
end Helmholtz.Interfaces.RayCompactness
end
