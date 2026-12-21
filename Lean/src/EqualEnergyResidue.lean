import EqualEnergyPlane
import WindowStoneLimit

/-!
Lemma 4.4, local equal-energy integral. Class C. The normalized
Lorentzian is exactly the scalar jump used in WindowStone. The limit
below is derived on the positive chart 0 ≤ s ≤ 1 for each transverse
coordinate t. No distributional coarea rule or unexplained density
factor is used. The full symbol still requires the other patches.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EqualEnergy

open Set MeasureTheory Filter WindowCommutators.Stone
open scoped Topology

def bandKernel (a b : ℝ) (z : Plane) (t ε s : ℝ) : ℝ :=
  poisson ε (energyGap a b z t s) * longSlope a b z s

def tested (A : Plane → Plane → ℝ) (z : Plane) (t s : ℝ) : ℝ :=
  A (momentum z s t) (z - momentum z s t)

def residue (A : Plane → Plane → ℝ) (a b : ℝ) (z : Plane) (t s : ℝ) : ℝ :=
  coareaWeight a b s * tested A z t s

def slice (A : Plane → Plane → ℝ) (a b : ℝ) (z : Plane) (t ε : ℝ) : ℝ :=
  ∫ s in Ioc (0:ℝ) 1, poisson ε (energyGap a b z t s) *
    (‖z‖^2 * tested A z t s)

theorem test_continuous {A : Plane → Plane → ℝ}
    (hA : Continuous (Function.uncurry A)) (z : Plane) :
    Continuous (Function.uncurry (tested A z)) := by
  have hp : Continuous (fun u : ℝ × ℝ => momentum z u.2 u.1) := by
    unfold momentum
    fun_prop
  exact hA.comp (hp.prodMk (continuous_const.sub hp))

theorem slope_continuous (a b : ℝ) (z : Plane) :
    Continuous (longSlope a b z) := by
  unfold longSlope affine
  fun_prop

theorem slope_nonneg {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : s ∈ Icc (0:ℝ) 1) (z : Plane) : 0 ≤ longSlope a b z s := by
  have h := positive_affine ha hb hs
  unfold longSlope
  positivity

theorem kernel_continuous {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : 0 < ε) (z : Plane) (t : ℝ) :
    Continuous (bandKernel a b z t ε) := by
  have hgap : Continuous (energyGap a b z t) :=
    continuous_iff_continuousAt.mpr fun s => (gap_derivative ha hb z t s).continuousAt
  have hp : Continuous (poisson ε) := by
    unfold poisson
    exact continuous_const.div (by fun_prop) (fun x => by positivity)
  exact (hp.comp hgap).mul (slope_continuous a b z)

theorem kernel_integral {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : 0 < ε) (z : Plane) (t : ℝ) :
    (∫ s in Ioc (0:ℝ) 1, bandKernel a b z t ε s) =
      mass ε (energyGap a b z t 0) (energyGap a b z t 1) 0 := by
  let F := energyGap a b z t
  have hd : ∀ s ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun r => Real.arctan (F r / ε) / Real.pi)
        (bandKernel a b z t ε s) s := by
    intro s _
    have h₀ := (poisson_primitive he 0 (F s)).comp s (gap_derivative ha hb z t s)
    simpa only [Function.comp_def, F, zero_sub, sub_zero, bandKernel, poisson, neg_sq] using h₀
  have hi := (kernel_continuous ha hb he z t).intervalIntegrable (μ := volume) 0 1
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, mass, sub_zero, sub_zero, sub_div]

/-- The chart includes exactly one crossing. The following lower bound
is global in s in the chart, so no deleted neighborhood is needed. -/
theorem crossing {a b m t : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ m/2) (ht : |t| ≤ 1) {z : Plane} (hz : z ≠ 0) :
    energyGap a b z t 0 < 0 ∧ 0 < energyGap a b z t 1 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc (0:ℝ) 1,
      c * |s - balanceRoot a b t| ≤ |energyGap a b z t s| := by
  have ha' := hm.trans_le ha
  have hb' := hm.trans_le hb
  have hzn := norm_pos_iff.mpr hz
  obtain ⟨h₀,h₁⟩ := endpoints hm ha hb hd ht
  obtain ⟨hr, hr₀⟩ := root_spec hm ha hb hd ht
  refine ⟨?_,?_, ‖z‖^2 * (2*m) / (a*b), by positivity, ?_⟩
  · rw [gap_formula ha' hb']
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (h₀.trans_lt (by linarith))) (by positivity)
  · rw [gap_formula ha' hb']
    exact div_pos (mul_pos (by positivity) ((by positivity : 0 < m/2).trans_le h₁)) (by positivity)
  · intro s hs
    have h := secant_lower hm ha hb hr hs t
    rw [hr₀, sub_zero] at h
    rw [gap_formula ha' hb', abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖z‖),
      abs_of_pos (mul_pos ha' hb')]
    calc
      _ = ‖z‖^2 * (2*m * |s-balanceRoot a b t|) / (a*b) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (by positivity)

/-- A continuity estimate adapted to the Lorentzian. Far from the root
the square of the spectral gap absorbs the entire oscillation. -/
theorem quadratic_modulus {G F : ℝ → ℝ} {r c : ℝ}
    (hg : ContinuousOn G (Icc (0:ℝ) 1)) (hr : r ∈ Icc (0:ℝ) 1)
    (hc : 0 < c) (hsep : ∀ s ∈ Icc (0:ℝ) 1, c * |s-r| ≤ |F s|)
    {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ Icc (0:ℝ) 1, |G s - G r| ≤ η + D*(F s)^2 := by
  obtain ⟨d,hd,hsmall⟩ := Metric.continuousOn_iff.mp hg r hr η hη
  have hcont : ContinuousOn (fun s => |G s-G r|) (Icc (0:ℝ) 1) :=
    (hg.sub continuousOn_const).abs
  obtain ⟨p,_,hp⟩ := isCompact_Icc.exists_isMaxOn ⟨r,hr⟩ hcont
  let D := |G p-G r|/(c*d)^2
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro s hs
  by_cases h : |s-r| < d
  · have he := hsmall s hs (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at he
    exact he.le.trans (le_add_of_nonneg_right (by positivity))
  have hh := (mul_le_mul_of_nonneg_left (le_of_not_gt h) hc.le).trans (hsep s hs)
  have hp' : (c*d)^2 ≤ (F s)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (mul_pos hc hd).le hh 2
  calc
    _ ≤ |G p-G r| := hp hs
    _ = D*(c*d)^2 := (div_mul_cancel₀ _ (by positivity : (c*d)^2 ≠ 0)).symm
    _ ≤ D*(F s)^2 := mul_le_mul_of_nonneg_left hp' hD
    _ ≤ _ := le_add_of_nonneg_left hη.le

theorem poisson_moment {ε : ℝ} (he : 0 < ε) (v : ℝ) :
    poisson ε v * v^2 ≤ ε/Real.pi := by
  unfold poisson
  calc
    _ = (ε / Real.pi) * (v^2 / (v^2 + ε^2)) := by
      have hp : 0 < v^2 + ε^2 := by positivity
      field_simp [Real.pi_pos.ne']
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity : 0 < v^2 + ε^2)).mpr
        (le_add_of_nonneg_right (sq_nonneg _)))

theorem unit_integrable {G : ℝ → ℝ} (hg : ContinuousOn G (Icc (0:ℝ) 1)) :
    IntegrableOn G (Ioc (0:ℝ) 1) := by
  have hu : ContinuousOn G (uIcc (0:ℝ) 1) := by rwa [uIcc_of_le zero_le_one]
  exact (show IntervalIntegrable G volume 0 1 from hu.intervalIntegrable).1


theorem kernel_error_bound {a b t ε η D r : ℝ} {z : Plane} {G : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hg : ContinuousOn G (Icc (0:ℝ) 1))
    (hmod : ∀ s ∈ Icc (0:ℝ) 1, |G s - G r| ≤ η + D*(energyGap a b z t s)^2) :
    ‖∫ s in Ioc (0:ℝ) 1, bandKernel a b z t ε s * (G s-G r)‖ ≤
      η + (D*(ε/Real.pi)) * (∫ s in Ioc (0:ℝ) 1, longSlope a b z s) := by
  let K := bandKernel a b z t ε
  let S := longSlope a b z
  have hK : Continuous K := kernel_continuous ha hb he z t
  have hS : Continuous S := slope_continuous a b z
  have hd : IntegrableOn (fun s => K s * (G s-G r)) (Ioc (0:ℝ) 1) :=
    unit_integrable (hK.continuousOn.mul (hg.sub continuousOn_const))
  have hi := ((hK.intervalIntegrable (μ := volume) 0 1).1.const_mul η)
  have hi' := ((hS.intervalIntegrable (μ := volume) 0 1).1.const_mul (D*(ε/Real.pi)))
  have hm : (∫ s in Ioc (0:ℝ) 1, K s) ≤ 1 := by
    unfold K
    rw [kernel_integral ha hb he]
    exact (le_abs_self _).trans (mass_abs _ _ _ _)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae hd.norm (hi.add hi') ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
    have hs₀ : 0 ≤ S s := slope_nonneg ha hb hs' z
    have hk₀ : 0 ≤ K s := mul_nonneg (poisson_nonneg he _) hs₀
    change ‖K s * (G s-G r)‖ ≤ η * K s + (D*(ε/Real.pi))* S s
    rw [norm_mul, Real.norm_of_nonneg hk₀, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hmod s hs') hk₀).trans ?_
    calc
      _ = η * K s + D * (poisson ε (energyGap a b z t s) *
          (energyGap a b z t s)^2) * S s := by unfold K bandKernel S; ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (poisson_moment he _) hD) hs₀)
  · change (∫ s in Ioc (0:ℝ) 1, η * K s + (D*(ε/Real.pi))*S s) ≤ _
    rw [integral_add hi hi', integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_of_le_one_right hη hm) le_rfl

theorem kernel_localizes {a b m t : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ m/2) (ht : |t| ≤ 1) {z : Plane} (hz : z ≠ 0)
    {G : ℝ → ℝ} (hg : ContinuousOn G (Icc (0:ℝ) 1)) :
    Tendsto (fun ε => ∫ s in Ioc (0:ℝ) 1, bandKernel a b z t ε s * G s)
      (𝓝[>] 0) (𝓝 (G (balanceRoot a b t))) := by
  obtain ⟨hf₀,hf₁,c,hc,hsep⟩ := crossing hm ha hb hd ht hz
  let r := balanceRoot a b t
  have hr : r ∈ Icc (0:ℝ) 1 := (root_spec hm ha hb hd ht).1
  let Z := ∫ s in Ioc (0:ℝ) 1, longSlope a b z s
  have herr : Tendsto (fun ε => ∫ s in Ioc (0:ℝ) 1,
      bandKernel a b z t ε s * (G s-G r)) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro δ hδ
    obtain ⟨D,hD,hmod⟩ := quadratic_modulus hg hr hc hsep (by positivity : 0 < δ/2)
    have hlim : Tendsto (fun ε : ℝ => (D*(ε/Real.pi))*Z) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun ε : ℝ => (D*(ε/Real.pi))*Z) := by fun_prop
      simpa using (hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    filter_upwards [self_mem_nhdsWithin, hlim.eventually
      (Iio_mem_nhds (by positivity : (0:ℝ) < δ/2))] with ε he hx
    rw [dist_zero_right]
    change (D*(ε/Real.pi))*Z < δ/2 at hx
    refine (kernel_error_bound (hm.trans_le ha) (hm.trans_le hb) he
      (by positivity) hD hg hmod).trans_lt ?_
    change δ/2 + (D*(ε/Real.pi))*Z < δ
    linarith only [hx]
  let l := energyGap a b z t 0
  let u := energyGap a b z t 1
  have hmass : Tendsto (fun ε : ℝ => mass ε l u 0) (𝓝[>] 0) (𝓝 1) := by
    have he : window l u 0 = 1 := by
      rw [window_values (show l < u from hf₀.trans hf₁)]
      rw [if_neg (not_or.mpr ⟨hf₀.ne',hf₁.ne⟩), if_pos ⟨hf₀,hf₁⟩]
    rw [← he]
    exact mass_limit _ _ _
  have htotal := herr.add (hmass.mul_const (G r))
  rw [one_mul, zero_add] at htotal
  apply htotal.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  have he' : 0 < ε := he
  have hk := kernel_continuous (hm.trans_le ha) (hm.trans_le hb) he' z t
  have hi := unit_integrable (hk.continuousOn.mul hg)
  have hi' := (hk.intervalIntegrable (μ := volume) 0 1).1.mul_const (G r)
  simp only [mul_sub]
  have hsub := integral_sub hi hi'
  simp only [Pi.mul_apply] at hsub
  rw [hsub, integral_mul_const,
    kernel_integral (hm.trans_le ha) (hm.trans_le hb) he']
  exact sub_add_cancel _ _

theorem residue_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {A : Plane → Plane → ℝ} (hA : Continuous (Function.uncurry A)) (z : Plane) (t : ℝ) :
    ContinuousOn (residue A a b z t) (Icc (0:ℝ) 1) := by
  have ht : Continuous (tested A z t) :=
    (test_continuous hA z).comp (continuous_const.prodMk continuous_id)
  have hw : ContinuousOn (coareaWeight a b) (Icc (0:ℝ) 1) := by
    unfold coareaWeight affine
    refine continuousOn_const.div (by fun_prop) ?_
    intro s hs
    have hp := positive_affine ha hb hs
    unfold affine at hp
    positivity
  exact hw.mul ht.continuousOn

/-- Lemma 4.4. The two-dimensional Jacobian |z|² cancels the scale
of the normal derivative. No division by the difference of the two
masses, or differentiability of the amplitude, is required. -/
theorem slice_limit {a b m t : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ m/2) (ht : |t| ≤ 1) {z : Plane} (hz : z ≠ 0)
    {A : Plane → Plane → ℝ} (hA : Continuous (Function.uncurry A)) :
    Tendsto (fun ε => slice A a b z t ε) (𝓝[>] 0)
      (𝓝 (residue A a b z t (balanceRoot a b t))) := by
  have ha' := hm.trans_le ha
  have hb' := hm.trans_le hb
  apply (kernel_localizes hm ha hb hd ht hz (residue_continuous ha' hb' hA z t)).congr'
  filter_upwards with ε
  unfold slice
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  unfold bandKernel residue
  rw [← jacobian_cancel ha' hb' hs' z]
  ring

#print axioms test_continuous
#print axioms slope_continuous
#print axioms slope_nonneg
#print axioms kernel_continuous
#print axioms kernel_integral
#print axioms crossing
#print axioms quadratic_modulus
#print axioms poisson_moment
#print axioms unit_integrable
#print axioms kernel_error_bound
#print axioms kernel_localizes
#print axioms residue_continuous
#print axioms slice_limit

end Helmholtz.Nontrapping.EqualEnergy
end
