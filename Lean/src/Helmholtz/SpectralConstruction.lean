import Helmholtz.Uniform

/-!
# Construction of the two windows in Theorem 1.1

The common hypotheses in §4 are Proposition 3.3 on intervals [ρL,L],
Proposition 4.1 for an actual radial multiplier, the weighted spectral prior
and the high-pass bound.  Neither the dyadic starting index nor the cost
of analytic continuation is an input.  All uniform constants are chosen after
the common analytic estimates, before considering either medium.
-/
noncomputable section
open Set MeasureTheory Metric Helmholtz.Data Helmholtz.Continuation
open Helmholtz2D.Radius

namespace Helmholtz.Nontrapping

/-- A multiplier equal to one on [1,2] captures the corresponding shell.
The angular representative allows us to use Plancherel without choosing
any pointwise version of the Hilbert-space Fourier transform. -/
theorem shell_captured {f : ℂ → ℂ} (hf : Continuous f)
    (ℓ : ℝ → ℂ) (hℓ : ∀ r ∈ Icc (1:ℝ) 2, ℓ r = 1) (j : ℕ) (g : Signal)
    (rep : AngularRepresentative g (fun ξ => ℓ ((1/2:ℝ)^j * ‖ξ‖) * f ξ)) :
    shellNorm f j ≤ ‖g‖ := by
  obtain ⟨hi, he⟩ := angular_energy rep
  have hs := (density_integrable hf _).mono_set
    (shell_in_ball (j := j) (le_refl ((2:ℝ)^(j+1))))
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg g)).mp
  change shellNorm f j ^ 2 ≤ ‖g‖ ^ 2
  rw [shell_energy, he]
  refine (setIntegral_mono_on hs hi.integrableOn (shell_measurable j) ?_).trans
    (setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => sq_nonneg _))
  intro x hx
  obtain ⟨hl, hu⟩ := shell_bounds hx
  have hr : (1/2:ℝ)^j * ‖x‖ ∈ Icc (1:ℝ) 2 := by
    rw [div_pow, one_pow, one_div, ← div_eq_inv_mul, Set.mem_Icc,
      le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), one_mul, mul_comm (2:ℝ)]
    exact ⟨hl, by simpa only [pow_succ] using hu.le⟩
  simp only [density, hℓ _ hr, one_mul, le_refl]

theorem quarter_mono {f : ℂ → ℂ} (hf : Continuous f) {R T : ℝ} (h : R ≤ T) :
    quarterNorm f R ≤ quarterNorm f T := by
  apply Real.sqrt_le_sqrt
  exact setIntegral_mono_set ((quarter_integrable hf T).mono_set Metric.ball_subset_closedBall)
    (Filter.Eventually.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (Filter.Eventually.of_forall fun _ hx => Metric.ball_subset_ball h hx)

/-- A closed ball, as in the manuscript, is contained in the open ball
of twice its radius. This avoids any sphere-null convention. -/
def quarterClosed (f : ℂ → ℂ) (R : ℝ) :=
  Real.sqrt (∫ x in closedBall (0:ℂ) R, quarterDensity f x)

theorem quarter_open {f : ℂ → ℂ} (hf : Continuous f) {R : ℝ} (h : 0 < R) :
    quarterClosed f R ≤ quarterNorm f (2 * R) := by
  apply Real.sqrt_le_sqrt
  exact setIntegral_mono_set ((quarter_integrable hf _).mono_set Metric.ball_subset_closedBall)
    (Filter.Eventually.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (Filter.Eventually.of_forall fun _ hx => Metric.closedBall_subset_ball (by linarith) hx)

/-- Both unweighted and negative Sobolev estimates follow from the
single H^s prior for the canonical profile. -/
theorem prior_bounds {u v : Medium} {s P : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ P)
    (hi : Integrable (priorDensity s (mediumProfile u v)))
    (hm : (∫ x, priorDensity s (mediumProfile u v) x) ≤ P ^ 2) :
    energyError u v ≤ P ∧ negativeNorm (mediumProfile u v) ≤ P := by
  obtain ⟨hd, he⟩ := medium_plancherel u v
  have hn := negative_integrable (profile_continuous u v) hd
  have h₁ : (∫ x, density (mediumProfile u v) x) ≤ P ^ 2 := by
    refine (integral_mono hd hi ?_).trans hm
    intro x
    exact le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_rpow (weight_bounds x).1 (by positivity))
  constructor
  · exact (sq_le_sq₀ (norm_nonneg _) hp).mp (he.trans_le h₁)
  · refine Real.sqrt_le_iff.mpr ⟨hp, (integral_mono hn hd ?_).trans h₁⟩
    intro x
    exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (weight_bounds x).1)

#print axioms shell_captured
#print axioms quarter_mono
#print axioms quarter_open
#print axioms prior_bounds

/-- Integer order for the low-frequency continuation.  Its upper bound
has no additive constant left over even if k₀ is very small. -/
theorem order_budget {ρ k₀ Λ C₀ c : ℝ} (hρ : 0 < ρ) (hk : 0 < k₀)
    (hΛ : 1 ≤ Λ) (hC₀ : 0 ≤ C₀) (hc : 0 < c) :
    ∃ R : ℝ, 0 < R ∧ ∀ κ : ℝ, k₀ ≤ κ → ∀ J : ℕ, (2:ℝ)^J ≤ 2*Λ*(1+κ) →
      ∃ n : ℕ, C₀ * (κ / ρ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ R*κ ∧ (2:ℝ)^J ≤ c*n := by
  have hl := zero_lt_one.trans_le hΛ
  let R := C₀/ρ + (2*Λ/c) * (1/k₀ + 1) + 1/k₀
  refine ⟨R, by unfold R; positivity, ?_⟩
  intro κ hκ J hj
  have hk' := hk.trans_le hκ
  let T := C₀ * (κ/ρ) + (2:ℝ)^J / c
  have hT : 0 ≤ T := by unfold T; positivity
  have h1 : 1 ≤ (1/k₀)*κ := by
    rw [one_div, ← div_eq_inv_mul]
    exact (one_le_div hk).mpr hκ
  have hle : T + 1 ≤ R * κ := by
    have hbound : (2:ℝ)^J ≤ 2*Λ*((1/k₀)*κ + κ) :=
      hj.trans (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity))
    calc
      T + 1 ≤ C₀ * (κ/ρ) + (2*Λ*((1/k₀)*κ + κ))/c + (1/k₀)*κ :=
        add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hbound hc.le)) h1
      _ = R*κ := by unfold R; ring
  refine ⟨⌈T⌉₊, ?_, (Nat.ceil_lt_add_one hT).le.trans hle, ?_⟩
  · exact (le_add_of_nonneg_right (by positivity : 0 ≤ (2:ℝ)^J/c)).trans (Nat.le_ceil T)
  · rw [mul_comm, ← div_le_iff₀ hc]
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ C₀*(κ/ρ))).trans (Nat.le_ceil T)

/-- Include bounded K. Here the upper condition is relevant only when a
shell is actually used. If K < b, cQ < 1 and J is positive. -/
theorem terminal_all {b K Q β c : ℝ} (hb : 0 < b) (hk : 0 < K)
    (hc : 0 < c) (hkq : K ≤ Q) (hq : Q ≤ β*K) (J d : ℕ) (hj : 0 < J)
    (hbudget : c * β * (2:ℝ)^(5*d) * b ≤ 1) :
    ∃ N n : ℕ, (J ≤ N → b / (1/2:ℝ)^N ≤ K) ∧
      (∀ j : ℕ, (2:ℝ)^j ≤ c*Q → j + 5*d ≤ N) ∧
      (∀ i < n, J+i + 5*d ≤ N) ∧ c*K ≤ (2:ℝ)^(J+n) := by
  by_cases h : b ≤ K
  · obtain ⟨N,n,hN,h',h'',ht⟩ := terminal_shells hb h hc hkq hq J d hbudget
    exact ⟨N,n,fun _ => hN,h',h'',ht⟩
  have hβ : 0 < β := by
    by_contra! hβ
    exact ((hk.trans_le hkq).trans_le hq).not_ge
      (mul_nonpos_of_nonpos_of_nonneg hβ hk.le)
  have hsmall : c * Q < 1 := calc
    _ ≤ c * (β * K) := mul_le_mul_of_nonneg_left hq hc.le
    _ = c * β * K := (mul_assoc _ _ _).symm
    _ < c * β * b := mul_lt_mul_of_pos_left (lt_of_not_ge h) (by positivity)
    _ ≤ c * β * (2:ℝ)^(5*d) * b := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))) hb.le
    _ ≤ 1 := hbudget
  refine ⟨0,0,fun h₀ => False.elim (hj.not_ge h₀),?_,
    fun _ hi => False.elim (Nat.not_lt_zero _ hi),?_⟩
  · intro j h'
    exact False.elim ((h'.trans_lt hsmall).not_ge (one_le_pow₀ (by norm_num)))
  · exact (mul_le_mul_of_nonneg_left hkq hc.le).trans
      (hsmall.le.trans (one_le_pow₀ (by norm_num)))

#print axioms order_budget
#print axioms terminal_all
end Helmholtz.Nontrapping

namespace Helmholtz.Main
open Helmholtz.Nontrapping

/-- Inputs independent of both frequency windows. The prior is a single
weighted L² integral for the physical contrast, relative to the Fourier
normalization of §3. The high-pass estimate remains an analytic input. -/
structure SpectralPriors (S : Set Medium) (p : ℕ) (s P E C : ℝ) : Prop where
  hp : 0 ≤ P
  hC : 0 ≤ C
  uniform : ∀ u ∈ S, ∀ v ∈ S, uniformError u v ≤ E
  integrable : ∀ u ∈ S, ∀ v ∈ S, Integrable (priorDensity s (mediumProfile u v))
  prior : ∀ u ∈ S, ∀ v ∈ S, (∫ x, priorDensity s (mediumProfile u v) x) ≤ P ^ 2
  inversion : ∀ u ∈ S, ∀ v ∈ S, ∀ c Q : ℝ, 0 < c → c ≤ 1 → 0 < Q →
    InversionInput (mediumProfile u v) p c Q C (uniformError u v)

/-- A common operator family for Proposition 4.1; the same far field
and the same pair of physical media determine the error, the Fourier
multiplier and both Sobolev quantities. -/
structure RadialBlocks (S : Set Medium) (F : Forward) where
  ℓ : ℝ → ℂ
  op : Medium → Medium → ℝ → Signal
  a : ℝ
  b : ℝ
  h₀ : ℝ
  C : ℝ
  C₁ : ℝ
  ha : 0 < a
  hab : a < b
  hh : 0 < h₀
  hC : 0 < C
  hc : 0 < C₁
  one : ∀ r ∈ Icc (1:ℝ) 2, ℓ r = 1
  multiplier : ∀ u ∈ S, ∀ v ∈ S, ∀ h : ℝ, 0 < h →
    AngularRepresentative (op u v h) (fun ξ => ℓ (h * ‖ξ‖) * mediumProfile u v ξ)
  integral : ∀ u ∈ S, ∀ v ∈ S, ∀ κ K : ℝ, 0 < κ →
    IntegrableOn (fun k => mismatch F u v k ^ 2) (Icc κ K)
  estimate : ∀ u ∈ S, ∀ v ∈ S, ∀ h : ℝ, 0 < h → h < h₀ →
    ‖op u v h‖ ≤ C * Real.sqrt h * window (mismatch F u v) a b h +
      C * Real.sqrt h * (quarterClosed (mediumProfile u v) (C₁/h) +
        negativeNorm (mediumProfile u v))

/-- A single version of Proposition 3.3 on all windows of the given
relative width. The tolerance can be any upper bound on this window. -/
def BallWindows (S : Set Medium) (F : Forward) (k₀ ρ C₀ C c : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ L δ : ℝ, k₀ ≤ L → 0 < δ → onSet F (Icc (ρ*L) L) δ u v →
    FourierBallBound (halfBall (mediumProfile u v)) L δ
      (negativeNorm (mediumProfile u v)) C₀ C c

variable {S : Set Medium} {F : Forward} {p : ℕ}
variable {s P E C k₀ K₀ α ρ C₀ U a : ℝ}

theorem lower_upper_windows (hk : 0 < k₀) (hK : k₀ < K₀)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hα : α ≤ ρ) (hmin : k₀/K₀ ≤ ρ)
    {K κ : ℝ} (hw : validWindow k₀ K₀ α K κ) :
    k₀ ≤ κ ∧ κ ≤ κ/ρ ∧ κ/ρ ≤ K ∧
      Icc (ρ*K) K ⊆ Icc κ K ∧ Icc (ρ*(κ/ρ)) (κ/ρ) ⊆ Icc κ K := by
  have hk' := hk.trans hK
  have hK' := hk'.trans_le hw.1
  have h : k₀ ≤ κ ∧ κ ≤ ρ*K := by
    rcases hw.2 with rfl | ⟨hl, hu⟩
    · exact ⟨le_rfl, ((div_le_iff₀ hk').mp hmin).trans
        (mul_le_mul_of_nonneg_left hw.1 hρ.le)⟩
    · exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_right hα hK'.le)⟩
  have h' : κ/ρ ≤ K := (div_le_iff₀ hρ).mpr (by rw [mul_comm]; exact h.2)
  have h'' : κ ≤ κ/ρ :=
    (le_div_iff₀ hρ).mpr (mul_le_of_le_one_right (hk.trans_le h.1).le hρ'.le)
  exact ⟨h.1, h'', h', Icc_subset_Icc h.2 le_rfl,
    Icc_subset_Icc (by rw [mul_comm, div_mul_cancel₀ _ hρ.ne']) h'⟩

/-- Build the real measurement data from the actual multiplier, without
assuming dyadic shell comparisons. The upper window may be empty. -/
theorem build_measurements (r : RadialBlocks S F)
    {u v : Medium} (hu : u ∈ S) (hv : v ∈ S)
    {K κ δ D A L : ℝ} {J d N : ℕ} (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hobs : onSet F (Icc κ K) δ u v)
    (hlo : κ ≤ r.a / (1/2:ℝ)^J) (hhi : J ≤ N → r.b / (1/2:ℝ)^N ≤ K)
    (hstart : (1/2:ℝ)^J < r.h₀) (hd : 2*r.C₁ ≤ (2:ℝ)^(d+1))
    (hcost : 2*r.C^2 ≤ A) (hdata : Real.sqrt (r.b-r.a) * δ ≤ L * D) :
    Nonempty (RealMeasurements K D (negativeNorm (mediumProfile u v)) A L J d N
      (fun k => quarterNorm (mediumProfile u v) ((2:ℝ)^(k+1))) (shellNorm (mediumProfile u v))) := by
  have hf := profile_continuous u v
  have hc := r.hc
  refine ⟨⟨mismatch F u v, r.op u v, quarterNorm (mediumProfile u v),
    r.a,r.b,r.C,2*r.C₁,r.h₀,κ,δ,r.ha,r.hab,hδ,r.hC.le,by positivity,
    hstart,hlo,hhi,hcost,hdata,fun k hk => ⟨mismatch_nonneg _ _ _ _, hobs k hk⟩,
    r.integral u hu v hv κ K hκ,hd,fun _ _ _ h => quarter_mono hf h,
    fun _ => rfl,?_,?_⟩⟩
  · intro j
    exact shell_captured hf r.ℓ r.one j _
      (r.multiplier u hu v hv ((1/2:ℝ)^j) (by positivity))
  · intro h hh hh'
    refine (r.estimate u hu v hv h hh hh').trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl)
        (mul_nonneg r.hC.le (Real.sqrt_nonneg _))))
    rw [mul_div_assoc]
    exact quarter_open hf (div_pos hc hh)

#print axioms lower_upper_windows
#print axioms build_measurements

/-- With ρ fixed, choose the full set of constants. Only the observation
interval changes with K and κ. In particular the same Fourier-ball
proposition is used at L = K and L = κ/ρ. -/
theorem spectral_family_from_propositions (hk : 0 < k₀) (hK : k₀ < K₀)
    (hs : 0 ≤ s) (hρ : 0 < ρ) (hρ' : ρ < 1) (hα : α ≤ ρ) (hmin : k₀/K₀ ≤ ρ)
    (hC₀ : 0 ≤ C₀) (hU : 0 < U) (ha : 0 < a)
    (prior : SpectralPriors S p s P E C) (r : RadialBlocks S F)
    (balls : BallWindows S F k₀ ρ C₀ U a) :
    ∃ σ c H β : ℝ, SpectralFamily S F p s k₀ K₀ α σ P c H β C := by
  obtain ⟨β,c₀,d₀,A₀,hβ,hc₀,hd₀,hA₀,hsmall⟩ := corollary_small hk hC₀ hU ha prior.hp
  obtain ⟨d,hd,_⟩ := dyadic_cover (2*r.C₁)
  have hd' : 2*r.C₁ ≤ (2:ℝ)^(d+1) := hd.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ d))
  let A := max 2 (2*r.C^2)
  obtain ⟨Λ,hΛ,start⟩ := starting_shells r.ha r.hh hU.le zero_le_one A (2*Real.sqrt 2) d
  obtain ⟨R,hR,ord⟩ := order_budget hρ hk hΛ hC₀ ha
  let σ := U * (R * Real.log (Real.exp 1 + R))
  have hσ : 0 < σ := mul_pos hU (mul_pos hR (zero_lt_one.trans_le (log_lower hR.le)))
  let L := max (U * Real.exp (σ*k₀)) (Real.sqrt (r.b-r.a))
  have hL : 0 ≤ L := (Real.sqrt_nonneg _).trans (le_max_right _ _)
  have hb := r.ha.trans r.hab
  have hβ' := zero_lt_one.trans hβ
  let B := β * (2:ℝ)^(5*d) * r.b
  have hB : 0 < B := by unfold B; positivity
  let c := min (min c₀ 1) (1/B)
  have hc : 0 < c := lt_min (lt_min hc₀ zero_lt_one) (by positivity)
  have hc' : c ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hcb : c * β * (2:ℝ)^(5*d) * r.b ≤ 1 := by
    have h := (le_div_iff₀ hB).mp (show c ≤ 1/B from min_le_right _ _)
    simpa only [B, mul_assoc] using h
  let T := P * c ^ (-(s + 1/2))
  let D₀ := (1 + Real.sqrt (shellCost A (2 * Real.sqrt 2) d)) *
      (4 * L + 2 * (T * β ^ (s + 1/2)))
  let H := max (max (max 2 P) (max E (P * c ^ (-s))))
    (max (C * (2 * Real.sqrt Real.pi + 1))
      (max (A₀ * (3/d₀)^3 + P * (2*c) ^ (-(s + 1/2))) D₀))
  have hpe := prior.hp
  have hpr (u : Medium) (hu : u ∈ S) (v : Medium) (hv : v ∈ S) :=
    prior_bounds hs hpe (prior.integrable u hu v hv) (prior.prior u hu v hv)
  refine ⟨σ, c, H, β, hσ, prior.hp, hc, hc', hβ, ?_, ?_, prior.hC, ?_,
    ?_, ?_, prior.integrable, prior.prior,
    fun u hu v hv Q hQ => prior.inversion u hu v hv c Q hc hc' hQ, ?_, ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  · exact le_max_of_le_right (le_max_left _ _)
  · exact fun u hu v hv => (hpr u hu v hv).1.trans
      (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  · exact fun u hu v hv => (prior.uniform u hu v hv).trans
      (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
  · intro u hu v hv K κ δ hw hδ obs Q hQ hbig
    obtain ⟨_,_,_,hsub,_⟩ := lower_upper_windows hk hK hρ hρ' hα hmin hw
    have hf := profile_continuous u v
    have hk' := hK.le.trans hw.1
    have bound := hsmall K δ δ (negativeNorm (mediumProfile u v))
      (halfBall (mediumProfile u v)) hk' hδ le_rfl (hpr u hu v hv).2
      (fun _ _ _ h => halfBall_mono hf h)
      (balls u hu v hv K δ hk' hδ (fun k hm => obs k (hsub hm))) hbig
    refine ⟨A₀, d₀, hA₀.le, hd₀, ?_,
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _))⟩
    rw [disk_profile]
    exact (halfBall_mono hf (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show c ≤ c₀ from (min_le_left _ _).trans (min_le_left _ _)) (by norm_num))
      (zero_le_one.trans hQ))).trans bound
  · intro u hu v hv K κ δ hw hδ obs Q D _ hcap
    obtain ⟨hκ,hκ',_,_,hsub⟩ := lower_upper_windows hk hK hρ hρ' hα hmin hw
    have hκ₀ := hk.trans_le hκ
    have hK' := (hk.trans hK).trans_le hw.1
    have hq : K ≤ Q := radius_ge hK' hδ
    obtain ⟨J,hl,hu',hstart,hlo,hab⟩ := start κ hκ₀.le
    have hj : 0 < J := by
      by_contra! hj
      rw [show J = 0 by omega, pow_zero] at hl
      have hmul := mul_le_mul_of_nonneg_right hΛ
        (show 0 ≤ 1+κ by positivity)
      linarith only [hl, hmul, hκ₀]
    obtain ⟨N,n,hhi,hradius,hcov,htail⟩ :=
      terminal_all hb hK' hc hq hcap.le J d hj hcb
    obtain ⟨m,hm,hm',hJ⟩ := ord κ hκ J hu'
    have hf := profile_continuous u v
    have hy : 0 ≤ negativeNorm (mediumProfile u v) := Real.sqrt_nonneg _
    have hbnd := balls u hu v hv (κ/ρ) δ (hκ.trans hκ') hδ
      (fun k hm => obs k (hsub hm))
    have low : halfBall (mediumProfile u v) ((2:ℝ)^J) ≤
        U * Real.exp (σ*k₀) * D + U * Real.exp (-((2:ℝ)^J)) * negativeNorm (mediumProfile u v) :=
      small_ball_real (k₀ := k₀) hκ₀ hκ' hy hU.le hδ.le le_rfl hR.le hm hm' hJ
        (fun _ _ _ h => halfBall_mono hf h) hbnd
    have hD : 0 < D := penalty_pos hδ
    have hδD : δ ≤ D := le_mul_of_one_le_left hδ.le
      (Real.one_le_exp_iff.mpr (mul_nonneg hσ.le (sub_nonneg.mpr hκ)))
    obtain ⟨data⟩ := build_measurements (N := N) r hu hv hκ₀ hδ.le obs hlo hhi hstart hd'
      (show 2*r.C^2 ≤ A from le_max_right _ _)
      (mul_le_mul (show Real.sqrt (r.b-r.a) ≤ L from le_max_right _ _) hδD hδ.le hL)
    refine ⟨J,d,N,n,hradius,⟨⟨A,L,P,U * Real.exp (-((2:ℝ)^J)),T,le_max_left _ _,hL,
      hpe,by positivity,by unfold T; positivity,hcov,data,?_,prior.prior u hu v hv,?_,hab,
      le_max_of_le_right (le_max_of_le_right (le_max_right _ _))⟩⟩⟩
    · exact low.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le) le_rfl)
    · have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hc hK') htail
        (show -(s + 1/2) ≤ 0 by linarith)
      rw [Real.mul_rpow hc.le hK'.le] at hpow
      unfold T
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow hpe

/-- Choose a fixed enlarged lower fraction to include the full interval
even if αK < k₀. The two applications of Proposition 3.3 then share all
constants, including those in the penalty. -/
theorem uniform_from_propositions (hk : 0 < k₀) (hK : k₀ < K₀)
    (hs : 0 ≤ s) (prior : SpectralPriors S p s P E C) (r : RadialBlocks S F)
    (balls : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C₀ U a : ℝ, 0 ≤ C₀ ∧ 0 < U ∧
      0 < a ∧ BallWindows S F k₀ ρ C₀ U a) :
    UniformInputs S F p s k₀ K₀ := by
  intro α hα hα'
  let ρ := max α (k₀/K₀)
  have hρ : 0 < ρ := hα.trans_le (le_max_left _ _)
  have hρ' : ρ < 1 := max_lt hα' ((div_lt_one (hk.trans hK)).mpr hK)
  obtain ⟨C₀,U,a,hC₀,hU,ha,hballs⟩ := balls ρ hρ hρ'
  obtain ⟨σ,c,H,β,h⟩ := spectral_family_from_propositions hk hK hs hρ hρ'
    (le_max_left _ _) (le_max_right _ _) hC₀ hU ha prior r hballs
  exact ⟨σ,P,c,H,β,C,h⟩

#print axioms spectral_family_from_propositions
#print axioms uniform_from_propositions

end Helmholtz.Main
end
