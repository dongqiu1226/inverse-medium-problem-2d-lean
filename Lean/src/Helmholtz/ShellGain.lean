import Helmholtz.LongChain

/-!
Proposition 4.1, lines 1319–1351, class C. Write W for the physical
cutoff γ² and β(ξ) for the rescaled cutoff β_original(ξ/(5B)).
Use actual complex L² signals. The input to W need not be integrable.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Metric FourierTransform LongChain
open scoped ComplexConjugate ContDiff

def ang (u : Signal) (ξ : Plane) : ℂ := turn⁻¹ • FT u (turn⁻¹ • ξ)

def phase (z ξ : Plane) : ℂ :=
  Complex.exp (((-inner ℝ z ξ : ℝ) : ℂ) * Complex.I)

def tr (g : Plane → ℂ) (ξ : Plane) : ℂ := ∫ z, phase z ξ * g z

theorem turn_pos : 0 < turn := by unfold turn; positivity

/-- Lines 1336–1349. The two angular coordinates each carry one copy
of the unitary normalization. -/
theorem angular_inner (u v : Signal) :
    (∫ ξ, ang v ξ * conj (ang u ξ)) = inner ℂ u v := by
  let F := fun ξ : Plane => FT v ξ * conj (FT u ξ)
  have he : (∫ ξ, F ξ) = inner ℂ u v := by
    exact (L2.inner_def (𝕜 := ℂ) (FT u) (FT v)).symm.trans (Lp.inner_fourier_eq u v)
  have hs := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane)
    F turn_pos.le
  rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,
    Complex.real_smul, Complex.ofReal_pow, he] at hs
  have hn : (turn:ℂ) ≠ 0 := by exact_mod_cast turn_pos.ne'
  calc
    _ = ∫ ξ : Plane, ((turn:ℂ)⁻¹)^2 * F (turn⁻¹ • ξ) := by
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [ang,F,Complex.real_smul,map_mul,Complex.conj_ofReal,Complex.ofReal_inv,
        map_inv₀]
      ring
    _ = _ := by rw [integral_const_mul, hs, ← mul_assoc, ← mul_pow,
                      inv_mul_cancel₀ hn,one_pow,one_mul]

/-- This formula is invoked only for compact physical cutoffs or tests. -/
theorem angular_integral (u : Signal) {g : Plane → ℂ}
    (hg : Integrable g) (he : (u : Plane → ℂ) =ᵐ[volume] g) :
    ∀ᵐ ξ ∂(volume : Measure Plane), ang u ξ = turn⁻¹ • tr g ξ := by
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Plane)
    (inv_ne_zero turn_pos.ne')
  filter_upwards [hq.ae_eq (fourier_ae u (hg.congr he.symm))] with ξ hξ
  change FT u (turn⁻¹ • ξ) = 𝓕 (u : Plane → ℂ) (turn⁻¹ • ξ) at hξ
  rw [ang, hξ, Real.fourier_congr_ae he, Real.fourier_eq', tr]
  apply congrArg (turn⁻¹ • ·)
  apply integral_congr_ae
  filter_upwards with x
  have hi : -2 * Real.pi * inner ℝ x (turn⁻¹ • ξ) = -inner ℝ x ξ := by
    rw [real_inner_smul_right]
    unfold turn
    field_simp [Real.pi_ne_zero] <;> ring
  simp only [hi,phase,smul_eq_mul]

/-- Line 1349. Construct the convolution factor on the angular frequency plane.
Γ(q) = (2π)⁻² ∫ exp(-i x·q) W(x) dx. -/
theorem window_spectrum (W : Plane → ℂ) (hw : ContDiff ℝ ∞ W)
    (hout : ∀ x : Plane, 5/4 ≤ ‖x‖ → W x = 0) :
    ∃ Γ : SchwartzMap Plane ℂ, ∀ ξ, Γ ξ = ((turn:ℂ)⁻¹)^2 * tr W ξ := by
  let G := fun z : Plane => W (turn • z)
  have hc : HasCompactSupport G := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) ((5/4)/turn))
    intro z hz
    simp only [mem_closedBall, dist_zero_right, not_le] at hz
    apply hout
    rw [norm_smul,Real.norm_of_nonneg turn_pos.le,mul_comm]
    exact ((div_lt_iff₀ turn_pos).mp hz).le
  have hd : ContDiff ℝ ∞ G := by unfold G; fun_prop
  refine ⟨𝓕 (hc.toSchwartzMap hd), ?_⟩
  intro ξ
  change 𝓕 G ξ = _
  rw [Real.fourier_eq']
  let J := fun z => phase z ξ * W z
  have hs := Measure.integral_comp_smul (volume : Measure Plane) J turn
  rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos turn_pos 2)),Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_pow] at hs
  refine Eq.trans ?_ (show (∫ z, J (turn • z)) = ((turn:ℂ)⁻¹)^2 * tr W ξ by
    simpa only [inv_pow, J, tr] using hs)
  apply integral_congr_ae
  filter_upwards with z
  simp only [J, G, phase, turn, real_inner_smul_left, neg_mul,smul_eq_mul]

/-- The modulated conjugate test is continuous and compactly supported. -/
theorem modulated_test (W : Plane → ℂ) (hw : ContDiff ℝ ∞ W)
    (hout : ∀ x : Plane, 5/4 ≤ ‖x‖ → W x = 0)
    (Γ : SchwartzMap Plane ℂ)
    (hΓ : ∀ ξ, Γ ξ = ((turn:ℂ)⁻¹)^2 * tr W ξ) (ξ : Plane) :
    ∃ t : Signal, ((t : Plane → ℂ) =ᵐ[volume] fun z => conj (phase z ξ * W z)) ∧
      ∀ᵐ η ∂(volume : Measure Plane), (turn:ℂ)⁻¹ * conj (ang t η) = Γ (ξ-η) := by
  let p := fun z => conj (phase z ξ * W z)
  have hC : Continuous p := by
    have hw' := hw.continuous
    unfold p phase
    fun_prop
  have hs : HasCompactSupport p := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (5/4))
    intro z hz
    simp only [mem_closedBall, dist_zero_right, not_le] at hz
    simp [p,hout z hz.le]
  have hp : MemLp p 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable]
    have hcont : Continuous (fun z => ‖p z‖^2) := by fun_prop
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (5/4))
    intro z hz
    simp only [mem_closedBall, dist_zero_right, not_le] at hz
    simp [p, hout z hz.le]
  let t : Signal := hp.toLp p
  have he : (t : Plane → ℂ) =ᵐ[volume] p := hp.coeFn_toLp
  refine ⟨t,he,?_⟩
  filter_upwards [angular_integral t (hC.integrable_of_hasCompactSupport hs) he] with η hη
  have hk : conj (tr p η) = tr W (ξ-η) := by
    unfold tr
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with z
    change conj (phase z η * conj (phase z ξ * W z)) = phase z (ξ-η) * W z
    rw [map_mul, starRingEnd_self_apply, ← mul_assoc, phase, phase, phase,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add, inner_sub_right]
    apply congrArg (fun q : ℂ => Complex.exp q * W z)
    push_cast
    ring
  rw [hη,Complex.real_smul,map_mul,Complex.conj_ofReal,Complex.ofReal_inv,
    hk,hΓ,pow_two,mul_assoc]

/-- Line 1349. Exact product-to-convolution identity by Plancherel, valid
for every input in L². There is no L¹ condition on the high-pass remainder. -/
theorem window_product (W : Plane → ℂ) (hw : ContDiff ℝ ∞ W)
    (hout : ∀ x : Plane, 5/4 ≤ ‖x‖ → W x = 0)
    (Γ : SchwartzMap Plane ℂ)
    (hΓ : ∀ ξ, Γ ξ = ((turn:ℂ)⁻¹)^2 * tr W ξ)
    (u r : Signal) (hr : ∀ᵐ z ∂(volume : Measure Plane), r z = W z * u z) :
    ∀ᵐ ξ ∂(volume : Measure Plane), ang r ξ = ∫ η, Γ (ξ-η) * ang u η := by
  obtain ⟨t₀,ht₀,_⟩ := modulated_test W hw hout Γ hΓ 0
  have hi : Integrable (r : Plane → ℂ) := by
    refine (L2.integrable_inner (𝕜 := ℂ) t₀ u).congr ?_
    filter_upwards [hr,ht₀] with z hz ht
    change u z * conj (t₀ z) = r z
    rw [hz,ht]
    simp [phase,mul_comm]
  filter_upwards [angular_integral r hi Filter.EventuallyEq.rfl] with ξ hξ
  obtain ⟨t,ht,ht'⟩ := modulated_test W hw hout Γ hΓ ξ
  have he : tr (r : Plane → ℂ) ξ = inner ℂ t u := by
    rw [tr,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr,ht] with z hz ht
    change phase z ξ * r z = u z * conj (t z)
    rw [hz,ht,starRingEnd_self_apply]
    ring
  rw [hξ,he,← angular_inner t u,Complex.real_smul,Complex.ofReal_inv,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ht'] with η hη
  rw [← hη]
  ring


/-- A representative with the exact angular norm. -/
theorem angular_signal (u : Signal) :
    ∃ g : Signal, (g : Plane → ℂ) =ᵐ[volume] ang u ∧ ‖g‖ = ‖u‖ := by
  have hmeas : Measurable (ang u) :=
    (show Measurable (fun _ : Plane => turn⁻¹) from measurable_const).smul
      ((Lp.stronglyMeasurable (FT u)).measurable.comp
        ((show Measurable (fun _ : Plane => turn⁻¹) from measurable_const).smul measurable_id))
  have hi : Integrable (fun ξ => ‖ang u ξ‖^2) := by
    have h := ((Lp.memLp (FT u)).norm.integrable_sq).comp_smul (inv_ne_zero turn_pos.ne')
    simpa only [ang,norm_smul,mul_pow] using h.const_mul (‖turn⁻¹‖^2)
  have hp := (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr hi
  let g : Signal := hp.toLp (ang u)
  have he : (g : Plane → ℂ) =ᵐ[volume] ang u := hp.coeFn_toLp
  refine ⟨g,he,?_⟩
  suffices hsq : ‖g‖^2 = ‖u‖^2 by nlinarith [norm_nonneg g, norm_nonneg u]
  let F := fun z => ang u (chart.symm z)
  have hr : AngularRepresentative u F := by
    unfold AngularRepresentative
    filter_upwards with η
    change ang u (chart.symm (chart η)) = ang u η
    rw [chart.symm_apply_apply]
  rw [signal_energy, (angular_energy hr).2, ← MeasureTheory.integral_comp chart (density F)]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [hx, density, F, chart.symm_apply_apply]

def Wgt (y : Plane) : ℝ := Real.sqrt (weight (chart y))

theorem weight_pos (y : Plane) : 0 < Wgt y :=
  Real.sqrt_pos.mpr (zero_lt_one.trans_le (weight_bounds _).1)

/-- The input to Schur has exactly the negative half-order norm of
the same two media as in the paper. -/
theorem negative_signal (a b : Data.Medium) :
    ∃ f : Signal, ‖f‖ = negativeNorm (mediumProfile a b) ∧
      ∀ᵐ y ∂(volume : Measure Plane), (Wgt y:ℂ) * f y = ang (contrast a b) y := by
  let F := mediumProfile a b
  let g := fun y : Plane => F (chart y) / (Wgt y:ℂ)
  have hw (y : Plane) : (Wgt y:ℂ) ≠ 0 := by exact_mod_cast (weight_pos y).ne'
  have hc : Continuous g := by
    have hF : Continuous F := profile_continuous a b
    exact (hF.comp chart.continuous).div (by unfold Wgt weight; fun_prop) hw
  have he : (fun y => ‖g y‖^2) = negativeDensity F ∘ chart := by
    funext y
    change ‖F (chart y) / (Wgt y : ℂ)‖^2 = (weight (chart y))⁻¹ * ‖F (chart y)‖^2
    rw [norm_div, Complex.norm_of_nonneg (weight_pos y).le, div_pow, Wgt,
      Real.sq_sqrt (zero_le_one.trans (weight_bounds (chart y)).1), div_eq_mul_inv, mul_comm]
  have hi := negative_integrable (profile_continuous a b) (medium_plancherel a b).1
  have hp : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable, he]
    exact (MeasureTheory.integrable_comp chart (negativeDensity F)).mpr hi
  let f : Signal := hp.toLp g
  have hf : (f : Plane → ℂ) =ᵐ[volume] g := hp.coeFn_toLp
  refine ⟨f,?_,?_⟩
  · have he' : ‖f‖^2 = ∫ y, negativeDensity F y := by
      rw [signal_energy, ← MeasureTheory.integral_comp chart (negativeDensity F)]
      apply integral_congr_ae
      filter_upwards [hf] with y hy
      rw [hy]
      exact congrFun he y
    change ‖f‖ = negativeNorm F
    rw [negativeNorm, ← he', Real.sqrt_sq (norm_nonneg _)]
  · filter_upwards [hf,profile_rep a b] with y hy hrep
    rw [hy]
    change (Wgt y:ℂ)*(F (chart y)/(Wgt y:ℂ)) = _
    rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ (hw y), mul_one]
    exact hrep

/-- An arbitrary scalar symbol, acting in angular frequency coordinates. -/
theorem angular_action {U : ℝ → Op} {m : Plane → ℂ} (hu : SymbolOf U m)
    {h : ℝ} (hh : 0 < h) (v : Signal) :
    ∀ᵐ ξ ∂(volume : Measure Plane), ang (U h v) ξ = m (h • ξ) * ang v ξ := by
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure Plane)
    (inv_ne_zero turn_pos.ne')
  have he : (FT (U h v) : Plane → ℂ) =ᵐ[volume]
      fun ξ => m ((turn*h) • ξ) * FT v ξ := hu h hh v
  filter_upwards [hm.ae_eq he] with ξ hξ
  change FT (U h v) (turn⁻¹ • ξ) =
    m ((turn*h) • (turn⁻¹ • ξ)) * FT v (turn⁻¹ • ξ) at hξ
  rw [smul_smul, show turn*h*turn⁻¹ = h by
    have := turn_pos
    field_simp <;> ring] at hξ
  rw [ang,ang,hξ,Complex.real_smul,Complex.real_smul]
  ring

/-- Lines 1142, 1334–1340. The open unit ball suffices since B may be
chosen strictly greater than one. The symbol β need not be radial. -/
theorem rescaled_cutoff {B : ℝ} (hB : 1 < B) (β : Plane → ℂ)
    (hb : ∀ z, ‖z‖ < 1 → β z = 1) :
    ∀ z : Plane, ‖z‖ ≤ 5 → β ((5*B)⁻¹ • z) = 1 := by
  intro z hz
  apply hb
  have hp : 0 < 5*B := by linarith
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_eq_div]
  exact (div_lt_iff₀ hp).mpr (by linarith)

/-- The multiplier decomposition is at the original scale of the test. -/
theorem high_pass {L : ℝ → Op} {β : Plane → ℂ} (hl : SymbolOf L β)
    {h : ℝ} (hh : 0 < h) (v : Signal) :
    ∀ᵐ ξ ∂(volume : Measure Plane),
      ang (v - L h v) ξ = (1 - β (h • ξ)) * ang v ξ := by
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure Plane)
    (inv_ne_zero turn_pos.ne')
  filter_upwards [hm.ae_eq (Lp.coeFn_sub (FT v) (FT (L h v))),
      angular_action hl hh v] with ξ hs he
  have hsub : ang (v-L h v) ξ = ang v ξ - ang (L h v) ξ := by
    change (FT v - FT (L h v)) (turn⁻¹ • ξ) =
      FT v (turn⁻¹ • ξ) - FT (L h v) (turn⁻¹ • ξ) at hs
    simp only [ang,map_sub,hs,smul_sub]
  rw [hsub,he]
  ring

/-- Lines 1335–1339. Eliminate the spatial cutoff from the full contrast
using the physical support of each medium difference. -/
theorem remainder_identity (W : Plane → ℂ) (hone : ∀ x : Plane, ‖x‖ ≤ 1 → W x = 1)
    (a b : Data.Medium) (l v : Signal)
    (hv : ∀ᵐ z ∂(volume : Measure Plane), v z = W z * l z) :
    ∀ᵐ z ∂(volume : Measure Plane),
      (contrast a b - v) z = W z * (contrast a b - l) z := by
  filter_upwards [difference_ae a b,hv,Lp.coeFn_sub (contrast a b) v,
    Lp.coeFn_sub (contrast a b) l] with z he hz hs ht
  have hm : W z * contrast a b z = contrast a b z := by
    rcases le_total ‖z‖ 1 with h | h
    · rw [hone z h, one_mul]
    · rw [← he]
      simp [mediumDifference, a.exterior z h, b.exterior z h]
  simp only [hs, ht, Pi.sub_apply, mul_sub, hm, hz]

def kernel (ℓ : ℝ → ℂ) (β : Plane → ℂ) (Γ : SchwartzMap Plane ℂ) (h : ℝ) (x y : Plane) :=
  ℓ (h*‖x‖) * Γ (x-y) * (1-β (h • y)) * (Wgt y : ℂ)

/-- Exact identification of the frequency kernel, including its Sobolev weight. -/
theorem kernel_formula {U L : ℝ → Op} {ℓ : ℝ → ℂ} {β : Plane → ℂ}
    (hu : SymbolOf U (fun ξ => ℓ ‖ξ‖)) (hl : SymbolOf L β)
    (W : Plane → ℂ) (hw : ContDiff ℝ ∞ W)
    (hout : ∀ x : Plane, 5/4 ≤ ‖x‖ → W x = 0)
    (hone : ∀ x : Plane, ‖x‖ ≤ 1 → W x = 1)
    (Γ : SchwartzMap Plane ℂ)
    (hΓ : ∀ ξ, Γ ξ = ((turn:ℂ)⁻¹)^2 * tr W ξ)
    {h : ℝ} (hh : 0 < h) (a b : Data.Medium) (v f g : Signal)
    (hv : ∀ᵐ z ∂(volume : Measure Plane), v z = W z * L h (contrast a b) z)
    (hf : ∀ᵐ y ∂(volume : Measure Plane), (Wgt y:ℂ) * f y = ang (contrast a b) y)
    (hg : (g : Plane → ℂ) =ᵐ[volume] ang (U h (contrast a b - v))) :
    ∀ᵐ x ∂(volume : Measure Plane), g x = ∫ y, kernel ℓ β Γ h x y * f y := by
  have hi := window_product W hw hout Γ hΓ _ _ (remainder_identity W hone a b _ _ hv)
  filter_upwards [hg, angular_action hu hh (contrast a b - v), hi] with x hx ha hx'
  change ang (U h (contrast a b - v)) x =
    ℓ ‖h • x‖ * ang (contrast a b - v) x at ha
  rw [norm_smul, Real.norm_of_nonneg hh.le] at ha
  rw [hx,ha,hx',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf,high_pass hl hh (contrast a b)] with y hy he
  rw [he,← hy,kernel]
  ring


/-- Lines 1340, 1349. The scaled support gap pays for any prescribed
number of powers, and one extra power absorbs the inverse Sobolev weight.
The constants do not depend on the media or on h. -/
theorem separation {h : ℝ} (hh : 0 < h) (hs : h ≤ 1) (x y : Plane)
    (hx : h*‖x‖ < 4) (hy : 5 < h*‖y‖) (N : ℕ) :
    Wgt y ≤ 6 * h^N * ‖x-y‖^(N+1) := by
  have ht : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le x (x-y)
  have hd : 1 ≤ h*‖x-y‖ := by nlinarith [mul_le_mul_of_nonneg_left ht hh.le]
  have hd₁ : 1 ≤ ‖x-y‖ := hd.trans (mul_le_of_le_one_left (norm_nonneg _) hs)
  have hxy : ‖x‖ ≤ 4 * ‖x-y‖ :=
    le_of_mul_le_mul_left (by nlinarith) hh
  have hw : Wgt y ≤ 6*‖x-y‖ := by
    have hm := (weight_bounds (chart y)).2.2
    rw [chart.norm_map] at hm
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (‖x-y‖-1)]⟩
  have hp : 1 ≤ (h*‖x-y‖)^N := one_le_pow₀ hd
  rw [mul_pow] at hp
  exact hw.trans (calc
    _ ≤ 6 * ‖x-y‖ * (h^N * ‖x-y‖^N) :=
      le_mul_of_one_le_right (by positivity) hp
    _ = _ := by rw [pow_succ]; ring)

theorem kernel_majorant {ℓ : ℝ → ℂ} {β : Plane → ℂ} {A h : ℝ} (hA : 0 ≤ A)
    (hℓ : ∀ r, 4 ≤ r → ℓ r = 0) (hb : ∀ z, ‖z‖ ≤ 5 → β z = 1)
    (hl : ∀ r, ‖ℓ r‖ ≤ A) (hb' : ∀ r, ‖1 - β r‖ ≤ A)
    (Γ : SchwartzMap Plane ℂ) (hh : 0 < h) (hs : h ≤ 1) (N : ℕ) (x y : Plane) :
    ‖kernel ℓ β Γ h x y‖ ≤
      6*A^2*h^N * (‖x-y‖^(N+1)*‖Γ (x-y)‖) := by
  by_cases hx : 4 ≤ h*‖x‖
  · rw [kernel,hℓ _ hx,zero_mul,zero_mul,zero_mul,norm_zero]
    positivity
  by_cases hy : h*‖y‖ ≤ 5
  · have hy' : ‖h • y‖ ≤ 5 := by rwa [norm_smul, Real.norm_of_nonneg hh.le]
    rw [kernel,hb _ hy',sub_self,mul_zero,zero_mul,norm_zero]
    positivity
  rw [kernel,norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg (weight_pos y).le]
  have hw := separation hh hs x y (lt_of_not_ge hx) (lt_of_not_ge hy) N
  calc
    _ ≤ A * ‖Γ (x-y)‖ * A * (6*h^N * ‖x-y‖^(N+1)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hl _) (norm_nonneg _))
        (hb' _) (norm_nonneg _) (by positivity)) hw (weight_pos y).le (by positivity)
    _ = _ := by ring

/-- Apply the existing complex L² Schur lemma. Translation invariance
supplies both masses. The integrability required by Schur is derived
from the column estimate for arbitrary f. -/
theorem difference_schur (K : Plane → Plane → ℂ) (hK : Continuous (Function.uncurry K))
    (P : Plane → ℝ) (hi : Integrable P) (hP : ∀ x y, ‖K x y‖ ≤ P (x-y))
    {B : ℝ} (hB : 0 < B) (hm : (∫ x, P x) ≤ B) (f g : Signal)
    (rep : ∀ᵐ x ∂(volume : Measure Plane), g x = ∫ y, K x y * f y) :
    ‖g‖ ≤ B * ‖f‖ := by
  have row (x : Plane) : Integrable (fun y => ‖K x y‖) ∧ (∫ y, ‖K x y‖) ≤ B := by
    have hc : Continuous (fun y => K x y) := hK.comp (continuous_const.prodMk continuous_id)
    have h := (hi.comp_sub_left x).mono_nonneg hc.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall (hP x))
    exact ⟨h, (integral_mono h (hi.comp_sub_left x) (hP x)).trans
      ((integral_sub_left_eq_self P volume x).trans_le hm)⟩
  have col (y : Plane) : Integrable (fun x => ‖K x y‖) ∧ (∫ x, ‖K x y‖) ≤ B := by
    have hc : Continuous (fun x => K x y) := hK.comp (continuous_id.prodMk continuous_const)
    have h := (hi.comp_sub_right y).mono_nonneg hc.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun x => hP x y)
    exact ⟨h, (integral_mono h (hi.comp_sub_right y) (fun x => hP x y)).trans
      ((integral_sub_right_eq_self (μ := volume) P y).trans_le hm)⟩
  have hw := weighted_kernel_integrable K f hK.measurable (Filter.Eventually.of_forall col)
  have hsq : Real.sqrt (B * B) = B := by rw [← sq,Real.sqrt_sq hB.le]
  refine (schur K f g hB hB.le hK.measurable (Filter.Eventually.of_forall row)
    (Filter.Eventually.of_forall col) ?_).trans_eq (by rw [hsq])
  filter_upwards [rep, hw.prod_right_ae] with x hx hw'
  refine ⟨?_,hx⟩
  have hc : Continuous (fun y => K x y) := hK.comp (continuous_const.prodMk continuous_id)
  change Integrable (fun y => ‖K x y‖ * ‖f y‖ ^ 2) at hw'
  refine ((row x).1.add hw').mono'
    (hc.aestronglyMeasurable.mul (Lp.stronglyMeasurable f).aestronglyMeasurable) ?_
  filter_upwards with y
  change ‖K x y * f y‖ ≤ ‖K x y‖ + ‖K x y‖ * ‖f y‖ ^ 2
  rw [norm_mul]
  have hh : ‖f y‖ ≤ 1 + ‖f y‖ ^ 2 := by nlinarith [sq_nonneg (‖f y‖-1)]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hh (norm_nonneg (K x y))

/-- Proposition 4.1, line 1349, all real orders. The test is allowed to
depend on the initial h, with no dependence in the order-wise constant.
There are no geometric assumptions beyond the contrast support used above. -/
theorem rapid_separation {U L : ℝ → Op} {ℓ : ℝ → ℂ} {β : Plane → ℂ}
    (hu : SymbolOf U (fun ξ => ℓ ‖ξ‖)) (hl : SymbolOf L β)
    (hℓ : Continuous ℓ) (hβ : Continuous β)
    (hℓ₀ : ∀ r, 4 ≤ r → ℓ r = 0) (hβ₁ : ∀ z, ‖z‖ ≤ 5 → β z = 1)
    {A : ℝ} (hA : 0 ≤ A) (hmℓ : ∀ r, ‖ℓ r‖ ≤ A) (hmβ : ∀ r, ‖1 - β r‖ ≤ A)
    (W : Plane → ℂ) (hw : ContDiff ℝ ∞ W)
    (hout : ∀ x : Plane, 5/4 ≤ ‖x‖ → W x = 0) (hone : ∀ x : Plane, ‖x‖ ≤ 1 → W x = 1) :
    ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
    ∀ a b : Data.Medium, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ v : Signal,
      (∀ᵐ z ∂(volume : Measure Plane), v z = W z * L h (contrast a b) z) →
      ‖U h (contrast a b - v)‖ ≤ C * h^M * negativeNorm (mediumProfile a b) := by
  obtain ⟨Γ,hΓ⟩ := window_spectrum W hw hout
  intro M _
  obtain ⟨N,hN⟩ := exists_nat_gt M
  let P := fun z : Plane => ‖z‖^(N+1) * ‖Γ z‖
  have hP : Integrable P := Γ.integrable_pow_mul volume (N+1)
  let C := 6*A^2 * (∫ z, P z) + 1
  have h₀ : 0 ≤ ∫ z, P z := integral_nonneg fun z => by unfold P; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro a b h hh hs v hv
  obtain ⟨f,hf,hf'⟩ := negative_signal a b
  obtain ⟨g,hg,hg'⟩ := angular_signal (U h (contrast a b - v))
  have hr := kernel_formula hu hl W hw hout hone Γ hΓ hh a b v f g hv hf' hg
  have hk : Continuous (Function.uncurry (kernel ℓ β Γ h)) := by
    have := Γ.continuous
    unfold Function.uncurry kernel Wgt weight
    fun_prop
  have hi : (∫ z, (6*A^2*h^N)*P z) ≤ C*h^M := by
    rw [integral_const_mul]
    calc
      _ = (6*A^2 * (∫ z, P z)) * h^N := by ring
      _ ≤ C * h^N := mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
      _ ≤ C * h^M := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hs hN.le) hC.le
  rw [← hg', ← hf]
  exact difference_schur _ hk _ (hP.const_mul (6*A^2*h^N))
    (kernel_majorant hA hℓ₀ hβ₁ hmℓ hmβ Γ hh hs N) (by positivity) hi f g hr


variable {ι : Type*}

/-- Proposition 4.1, lines 1319–1351. Invoke the proved separation estimate
after the fixed-test elimination. The near branch only needs to identify
the projected test and establish the remaining observation and Sobolev bounds.
The auxiliary block and the far-branch prior are explicit open inputs. -/
theorem radial_of_projected (S : Set Data.Medium) (F : Data.Forward)
    (pair : ι → Data.Medium × Data.Medium)
    (U : ℝ → Op) (ℓ : ℝ → ℂ) (ok : ι → Signal → Prop)
    (V : Signal → ℝ) (ev : ι → Signal → ℝ → ℝ)
    {A B H d C C₁ ε d' D : ℝ} (ha : 0 < A) (hab : A < B) (hH : 0 < H)
    (hd : 0 < d) (hc : 0 < C) (hc₁ : 0 < C₁) (hε : 0 < ε) (hd' : 0 < d')
    (hℓ : ∀ r ∈ Set.Icc (1:ℝ) 2, ℓ r = 1) (hu : SymbolOf U (fun ξ => ℓ ‖ξ‖))
    (hD : 0 ≤ D) (hl : ∀ r : ℝ, 0 ≤ r → ‖ℓ r‖ ≤ D * r^2)
    (L : ℝ → Op) (β : Plane → ℂ) (hlow : SymbolOf L β)
    (hellc : Continuous ℓ) (hbetac : Continuous β)
    (hell₀ : ∀ r, 4 ≤ r → ℓ r = 0) (hb₁ : ∀ z, ‖z‖ ≤ 5 → β z = 1)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hmℓ : ∀ r, ‖ℓ r‖ ≤ T₀) (hmβ : ∀ r, ‖1 - β r‖ ≤ T₀)
    (W : Plane → ℂ) (hw : ContDiff ℝ ∞ W)
    (hout : ∀ x : Plane, 5/4 ≤ ‖x‖ → W x = 0) (hone : ∀ x : Plane, ‖x‖ ≤ 1 → W x = 1)
    (prior : ∀ x ∈ S, ∀ y ∈ S, ∃ g : Signal, ‖g‖ ≤ C ∧
      ∀ᵐ ξ ∂(volume : Measure Plane), ‖g ξ‖ = (turn * ‖ξ‖)^2 * ‖FT (contrast x y) ξ‖)
    (aux : Auxiliary U ok V ev A B H d) (hv : ∀ i v, ok i v → 0 ≤ V v)
    (hi : ∀ x ∈ S, ∀ y ∈ S, ∀ κ K : ℝ, 0 < κ →
      IntegrableOn (fun k => Data.mismatch F x y k ^ 2) (Set.Icc κ K))
    (physical : ∀ x ∈ S, ∀ y ∈ S, ∀ h : ℝ, 0 < h → h < d' →
      let f := mediumProfile x y
      let Y := negativeNorm f
      (∃ i v, pair i = (x,y) ∧ ok i v ∧
        IntegrableOn (fun k => ev i v k ^ 2) (Set.Icc (A/h) (B/h)) ∧
        (∀ k ∈ Set.Icc (A/h) (B/h), 0 ≤ ev i v k ∧
          ev i v k ≤ C * (Data.mismatch F x y k + Y)) ∧
        V v ≤ C * quarterClosed f (C₁/h) ∧
        (∀ᵐ z ∂(volume : Measure Plane), v z = W z * L h (contrast x y) z)) ∨
      ε ≤ Y) :
    ∃ b : Helmholtz.Main.RadialBlocks S F,
      b.a = A ∧ b.b = B ∧ b.C₁ = C₁ ∧ b.ℓ = ℓ ∧
      b.op = fun x y h => U h (contrast x y) := by
  obtain ⟨J,_,hsep⟩ := rapid_separation hu hlow hellc hbetac hell₀ hb₁ hT₀
    hmℓ hmβ W hw hout hone 1 zero_lt_one
  let T := max C J
  have hC : C ≤ T := le_max_left _ _
  have hT : 0 < T := hc.trans_le hC
  refine radial_blocks S F pair U ℓ ok V ev ha hab hH hd hT hc₁ hε
    (lt_min hd' zero_lt_one) hℓ hu hD hl ?_ aux hv hi ?_
  · intro x hx y hy
    obtain ⟨g,hg,hg'⟩ := prior x hx y hy
    exact ⟨g,hg.trans hC,hg'⟩
  · intro x hx y hy h hh hs
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
    rcases physical x hx y hy h hh h₁ with ⟨i,v,hp,hok,hint,hcomp,htr,he⟩ | hfar
    · refine Or.inl ⟨i,v,hp,hok,hint,?_,htr.trans
        (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)), ?_⟩
      · intro k hk
        obtain ⟨hne,hbd⟩ := hcomp k hk
        exact ⟨hne,hbd.trans (mul_le_mul_of_nonneg_right hC
          (add_nonneg (Data.mismatch_nonneg _ _ _ _) (Real.sqrt_nonneg _)))⟩
      · have hbound := hsep x y h hh h₂.le v he
        rw [Real.rpow_one] at hbound
        exact hbound.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right C J) hh.le) (Real.sqrt_nonneg _))
    · exact Or.inr hfar

#print axioms turn_pos
#print axioms angular_inner
#print axioms angular_integral
#print axioms window_spectrum
#print axioms modulated_test
#print axioms window_product
#print axioms angular_signal
#print axioms weight_pos
#print axioms negative_signal
#print axioms angular_action
#print axioms rescaled_cutoff
#print axioms high_pass
#print axioms remainder_identity
#print axioms kernel_formula
#print axioms separation
#print axioms kernel_majorant
#print axioms difference_schur
#print axioms rapid_separation
#print axioms radial_of_projected

end Helmholtz.Nontrapping.ShellGain
end
