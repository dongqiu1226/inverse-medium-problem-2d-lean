import WindowCommutators

/-!
Lemma 4.2, generation and differentiation on an energy window. Class C
auxiliary lemmas for the spectral model in WindowCommutators. Exact source
lines await manuscript comparison. U and Q are supplied by spectral
calculus. All dynamical assertions below follow from their multiplier
identities, the input support and the stated local cutoff estimates.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def StrongDomain (U : ℝ → Op) : Set Signal :=
  {f | DifferentiableAt ℝ (fun t => U t f) 0}

def generator (U : ℝ → Op) (f : Signal) : Signal :=
  deriv (fun t => U t f) 0

def InBand (Φ : Coordinates μ) (E : Ω → ℝ) (Λ : ℝ) (f : Signal) : Prop :=
  ∀ᵐ x ∂μ, Λ < |E x| → Φ f x = 0

variable {Φ : Coordinates μ} {E : Ω → ℝ} {speed h Λ : ℝ} {U : ℝ → Op} {Q : Op}

/-- The input operator may include an arbitrary bounded right factor. -/
theorem prepared_in_band {m : Ω → ℂ} {L : Op} (low : Mult Φ m L)
    (hm : ∀ x, Λ < |E x| → m x = 0) (A : Op) (f : Signal) :
    InBand Φ E Λ ((L.comp A) f) := by
  unfold InBand
  filter_upwards [low (A f)] with x hx
  intro he
  change Φ (L (A f)) x = 0
  rw [hx, hm x he, zero_mul]

theorem evolution_zero (ev : ∀ t, Mult Φ (phase E (speed*t) h) (U t))
    (f : Signal) : U 0 f = f := by
  apply Φ.injective
  apply Lp.ext
  filter_upwards [ev 0 f] with x hx
  rw [hx]
  simp [phase]

/-- The sign of speed is unrestricted, including the reversed flow. -/
theorem evolution_add (ev : ∀ t, Mult Φ (phase E (speed*t) h) (U t))
    (s t : ℝ) (f : Signal) : U (s+t) f = U s (U t f) := by
  apply Φ.injective
  apply Lp.ext
  filter_upwards [ev (s+t) f, ev s (U t f), ev t f] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, ← mul_assoc]
  apply congrArg (fun z : ℂ => z * Φ f x)
  unfold phase
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

theorem evolution_norm (ev : ∀ t, Mult Φ (phase E (speed*t) h) (U t))
    (t : ℝ) (f : Signal) : ‖U t f‖ = ‖f‖ := by
  have bound (s : ℝ) (u : Signal) : ‖U s u‖ ≤ ‖u‖ := by
    have hU : ‖U s‖ ≤ 1 := by
      refine mult_bound (ev s) zero_le_one ?_
      intro x
      rw [phase, Complex.norm_exp]
      simp
    exact ((U s).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hU)
  refine le_antisymm (bound t f) ?_
  have hb := bound (-t) (U t f)
  rwa [← evolution_add ev, neg_add_cancel, evolution_zero ev] at hb

theorem evolution_preserves_band (ev : ∀ t, Mult Φ (phase E (speed*t) h) (U t))
    {f : Signal} (hf : InBand Φ E Λ f) (t : ℝ) : InBand Φ E Λ (U t f) := by
  unfold InBand at hf ⊢
  filter_upwards [hf, ev t f] with x hx hp
  intro hE
  rw [hp, hx hE, mul_zero]

/-- Skewness in the underlying real Hilbert space follows by differentiating
the conserved squared norm. This argument applies beyond the energy band. -/
theorem generator_skew (ev : ∀ t, Mult Φ (phase E (speed*t) h) (U t)) :
    ∀ f ∈ StrongDomain U, inner ℝ f (generator U f) = 0 := by
  intro f hf
  have hd : HasDerivAt (fun t => U t f) (generator U f) 0 :=
    (show DifferentiableAt ℝ (fun t => U t f) 0 from hf).hasDerivAt
  have hsq := hd.inner ℝ hd
  have hsum : HasDerivAt (fun _ : ℝ => ‖f‖^2)
      (inner ℝ f (generator U f) + inner ℝ (generator U f) f) 0 := by
    simpa only [real_inner_self_eq_norm_sq, evolution_zero ev, evolution_norm ev] using hsq
  have hz := hsum.unique (hasDerivAt_const (0 : ℝ) (‖f‖^2))
  have he : inner ℝ (generator U f) f = inner ℝ f (generator U f) := real_inner_comm _ _
  linarith only [hz, he]

/-- Scalar differentiability is converted into a single radius for all
spectral points. This avoids any domination assumption for a varying
difference quotient in L². -/
theorem exponential_remainder (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ →
      ‖Complex.exp z - 1 - z‖ ≤ ε * ‖z‖ := by
  have hd : HasDerivAt Complex.exp 1 0 := by
    simpa using Complex.hasDerivAt_exp (0 : ℂ)
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hd
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, ‖Complex.exp z - 1 - z‖ ≤ ε * ‖z‖ := by
    simpa only [zero_add, add_zero, Complex.exp_zero, smul_eq_mul, mul_one] using hd he
  change {z : ℂ | ‖Complex.exp z - 1 - z‖ ≤ ε * ‖z‖} ∈ 𝓝 0 at hnear
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  exact hball (show z ∈ Metric.ball (0 : ℂ) δ by simpa using hz)

def rate (speed h : ℝ) : ℂ := ((-speed / h : ℝ) : ℂ) * Complex.I

theorem phase_rate (speed t h : ℝ) (E : Ω → ℝ) (x : Ω) :
    phase E (speed*t) h x = Complex.exp ((t : ℂ) * (rate speed h * (E x : ℂ))) := by
  unfold phase rate
  apply congrArg Complex.exp
  push_cast
  ring

/-- The clipped multiplier realizes the generator on band-limited data.
The factor -i speed/h has been included exactly once. -/
theorem band_rate (clip : Mult Φ (clipped E Λ) Q) {f : Signal}
    (hf : InBand Φ E Λ f) (speed h : ℝ) :
    ∀ᵐ x ∂μ, Φ (rate speed h • Q f) x =
      (rate speed h * (E x : ℂ)) * Φ f x := by
  unfold InBand at hf
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (rate speed h) (Φ (Q f)), clip f, hf] with x hs hc hz
  rw [hs, Pi.smul_apply, smul_eq_mul, hc]
  by_cases hx : |E x| ≤ Λ
  · rw [clipped, if_pos hx, mul_assoc]
  · rw [hz (lt_of_not_ge hx), mul_zero, mul_zero, mul_zero]

theorem time_smul (t : ℝ) (z : Signal) : t • z = (t : ℂ) • z := by
  calc
    _ = t • ((1 : ℂ) • z) := by rw [one_smul]
    _ = (t • (1 : ℂ)) • z := (smul_assoc t (1 : ℂ) z).symm
    _ = _ := by rw [Complex.real_smul, mul_one]

/-- An explicit L² estimate for the difference quotient numerator. No
pointwise smoothness of a physical-space representative is required. -/
theorem band_remainder (ev : ∀ t, Mult Φ (phase E (speed*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) {f : Signal} (hf : InBand Φ E Λ f)
    {K ε δ : ℝ} (hK : 0 < K) (hfreq : ‖rate speed h‖ * Λ ≤ K)
    (he : 0 < ε) (hext : ∀ z : ℂ, ‖z‖ < δ → ‖Complex.exp z - 1 - z‖ ≤ ε * ‖z‖)
    {t : ℝ} (ht : ‖t‖ * K < δ) :
    ‖U t f - f - t • (rate speed h • Q f)‖ ≤ ε * (‖t‖ * K) * ‖f‖ := by
  let g := rate speed h • Q f
  let B := ε * (‖t‖ * K)
  have hB : 0 ≤ B := by unfold B; positivity
  have hrate := band_rate clip hf speed h
  unfold InBand at hf
  have hu : ‖Φ (U t f - f - (t : ℂ) • g)‖ ≤ ‖(B : ℂ) • Φ f‖ := by
    rw [map_sub, map_sub, map_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (Φ (U t f) - Φ f) ((t : ℂ) • Φ g),
      Lp.coeFn_sub (Φ (U t f)) (Φ f), Lp.coeFn_smul (t : ℂ) (Φ g),
      Lp.coeFn_smul (B : ℂ) (Φ f), hrate, ev t f, hf] with x h₁ h₂ h₃ h₄ hg hu hx
    change Φ g x = (rate speed h * (E x : ℂ)) * Φ f x at hg
    change (Φ (U t f) - Φ f - (t : ℂ) • Φ g) x =
      (Φ (U t f) - Φ f) x - ((t : ℂ) • Φ g) x at h₁
    rw [h₁, h₂, Pi.sub_apply, h₃, Pi.smul_apply, hg, hu, h₄, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    by_cases hs : Λ < |E x|
    · simp [hx hs]
    let z := (t : ℂ) * (rate speed h * (E x : ℂ))
    have hz : ‖z‖ ≤ ‖t‖ * K := by
      unfold z
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs (E x)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (le_of_not_gt hs) (norm_nonneg _)).trans hfreq)
        (norm_nonneg _)
    rw [phase_rate]
    have heq : Complex.exp z * Φ f x - Φ f x -
        (t : ℂ) * (rate speed h * (E x : ℂ) * Φ f x) =
        (Complex.exp z - 1 - z) * Φ f x := by unfold z; ring
    rw [heq, norm_mul, norm_mul, Complex.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right ((hext z (hz.trans_lt ht)).trans
      (mul_le_mul_of_nonneg_left hz he.le)) (norm_nonneg _)
  rw [Φ.norm_map, norm_smul, Complex.norm_of_nonneg hB, Φ.norm_map] at hu
  rw [time_smul]
  exact hu

/-- Band-limited data are in the strong domain. The radius in the
difference quotient may depend on h, since this is differentiability
at each h. The propagation constants below will have a separate order
of quantifiers. -/
theorem band_derivative (ev : ∀ t, Mult Φ (phase E (speed*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    {f : Signal} (hf : InBand Φ E Λ f) :
    HasDerivAt (fun t => U t f) (rate speed h • Q f) 0 := by
  let K := ‖rate speed h‖ * Λ + 1
  have hK : 0 < K := by unfold K; positivity
  have hk : ‖rate speed h‖ * Λ ≤ K := le_add_of_nonneg_right zero_le_one
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let η := ε / (K * (‖f‖ + 1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, rem⟩ := exponential_remainder η hη
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < δ/K by positivity)] with t ht
  have ht' : ‖t‖ * K < δ :=
    (lt_div_iff₀ hK).mp (by simpa only [Metric.mem_ball, dist_zero_right] using ht)
  have hres := band_remainder ev clip hf hK hk hη rem ht'
  have heq : η * (K * (‖f‖ + 1)) = ε := by
    unfold η
    exact div_mul_cancel₀ ε (by positivity)
  have hle : ‖U t f - f - t • (rate speed h • Q f)‖ ≤ ε * ‖t‖ := by
    refine hres.trans ?_
    calc
      _ ≤ η * (‖t‖ * K) * (‖f‖ + 1) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = η * (K * (‖f‖ + 1)) * ‖t‖ := by ring
      _ = _ := by rw [heq]
  simpa only [zero_add, add_zero, evolution_zero ev] using hle

/-- Translating the derivative at zero uses the exact group law.
The generator is evaluated on the evolved vector. -/
theorem band_evolves (ev : ∀ t, Mult Φ (phase E (speed*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    {f : Signal} (hf : InBand Φ E Λ f) (t : ℝ) :
    U t f ∈ StrongDomain U ∧
    generator U (U t f) = rate speed h • Q (U t f) ∧
    HasDerivAt (fun s => U s f) (generator U (U t f)) t := by
  have hd := band_derivative ev clip hΛ (evolution_preserves_band ev hf t)
  refine ⟨hd.differentiableAt, hd.deriv, ?_⟩
  have hz : HasDerivAt (fun s => U s (U t f)) (generator U (U t f)) 0 :=
    hd.differentiableAt.hasDerivAt
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hz ⊢
  simpa only [zero_add, add_zero, evolution_zero ev, ← evolution_add ev, add_comm t] using hz

/-- Output-side regularization is a sufficient condition for the domain
inclusion required by moving_chain. Neither A nor the regularized test
needs to commute with the generator. -/
theorem regularized_range (ev : ∀ t, Mult Φ (phase E (speed*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    {m : Ω → ℂ} {L : Op} (low : Mult Φ m L)
    (hm : ∀ x, Λ < |E x| → m x = 0) (A : ROp) (f : Signal) :
    ((L.restrictScalars ℝ).comp A) f ∈ StrongDomain U := by
  have hb : InBand Φ E Λ (L (A f)) := by
    unfold InBand
    filter_upwards [low (A f)] with x hx
    intro he
    rw [hx, hm x he, zero_mul]
  exact (band_derivative ev clip hΛ hb).differentiableAt

/-- Lemma 4.2, propagation after a genuine energy window L and arbitrary
input operator A. There are no input trajectory derivatives, domain
hypotheses on the evolved state or skewness assumptions. The remaining
inputs concern instantaneous cutoffs and their Heisenberg defects. -/
theorem propagation_from_phase {T α : ℝ} (hT : 0 ≤ T) (hα : 0 < α) :
    ∀ M : ℝ, 0 < M → ∃ N : ℕ, 0 < N ∧ ∀ C : ℝ, 1 ≤ C →
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (Φ : Coordinates μ) (E : Ω → ℝ) (speed : ℝ) (U : ℝ → Op)
      (Λ D : ℝ) (Q L A : Op) (m : Ω → ℂ) (B dB : ℕ → ℝ → ROp),
    0 ≤ Λ → 0 ≤ D →
    (∀ t, Mult Φ (phase E (speed*t) h) (U t)) →
    Mult Φ (clipped E Λ) Q →
    Mult Φ m L → (∀ x, Λ < |E x| → m x = 0) → (∀ x, ‖m x‖ ≤ D) →
    D * ‖A‖ ≤ C →
    (∀ t ∈ Set.Icc 0 T, ‖B 0 t‖ ≤ C) →
    (∀ j < N, ‖(B (j+1) 0).comp ((L.comp A).restrictScalars ℝ)‖ ≤ C*h^((N : ℝ)*α)) →
    (∀ j < N, ∀ t ∈ Set.Icc 0 T, HasDerivAt (B (j+1)) (dB (j+1) t) t) →
    (∀ j < N, ∀ t ∈ Set.Icc 0 T, ∀ f ∈ StrongDomain U,
      B (j+1) t f ∈ StrongDomain U) →
    (∀ j < N, ∀ t ∈ Set.Icc 0 T, ∃ J R : ROp,
      ‖J‖ ≤ C*h^α ∧ ‖R‖ ≤ C*h^((N : ℝ)*α) ∧
      ∀ f ∈ StrongDomain U,
        defect (generator U) (B (j+1) t) (dB (j+1) t) f = J (B j t f) + R f) →
    ∀ t ∈ Set.Icc 0 T,
      ‖(B N t).comp (((U t).comp (L.comp A)).restrictScalars ℝ)‖ ≤ K*h^M := by
  intro M hM
  obtain ⟨N, hn, step⟩ := moving_all_orders (μ := μ) hT hα M hM
  refine ⟨N, hn, ?_⟩
  intro C hC
  obtain ⟨K, hK, bound⟩ := step C hC
  refine ⟨K, hK, ?_⟩
  intro h hh hs Φ E speed U Λ D Q L A m B dB hΛ hD ev clip low hm mb hA base init diff pres loc
  have hP : ‖L.comp A‖ ≤ C :=
    (L.opNorm_comp_le A).trans ((mul_le_mul_of_nonneg_right
      (mult_bound low hD mb) (norm_nonneg _)).trans hA)
  have traj (f : Signal) (s : ℝ) :=
    band_evolves ev clip hΛ (prepared_in_band low hm A f) s
  exact bound h hh hs Φ E speed U (generator U) (StrongDomain U)
    (L.comp A) B dB (fun s _ => ev s) (generator_skew ev) hP
    (fun f s _ => (traj f s).2.2) (fun f s _ => (traj f s).1)
    base init diff pres loc

#print axioms prepared_in_band
#print axioms evolution_zero
#print axioms evolution_add
#print axioms evolution_norm
#print axioms evolution_preserves_band
#print axioms generator_skew
#print axioms exponential_remainder
#print axioms phase_rate
#print axioms band_rate
#print axioms time_smul
#print axioms band_remainder
#print axioms band_derivative
#print axioms band_evolves
#print axioms regularized_range
#print axioms propagation_from_phase

end Helmholtz.Nontrapping.WindowCommutators
end
