import Helmholtz.ScaleIteration

/-!
Section 4, Lemma 4.2, energy-window step and the propagation of separated
pieces. Class C auxiliary proofs. Exact source lines await comparison with
the manuscript. There are no semiclassical propagation axioms here.

The physical space is the project's complex L² on the plane. A spectral
representation may include multiplicities. The generator need only act on
the vectors listed in OnDomain. No boundedness of the full generator is
assumed. The estimates are uniform in the choice of spectral representation.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators

open MeasureTheory

abbrev Op := Signal →L[ℂ] Signal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

abbrev Coordinates (μ : Measure Ω) := Signal →ₗᵢ[ℂ] Lp ℂ 2 μ

/-- Equality on representatives in a given spectral representation. -/
def Mult (Φ : Coordinates μ) (m : Ω → ℂ) (A : Op) : Prop :=
  ∀ f : Signal, ∀ᵐ x ∂μ, Φ (A f) x = m x * Φ f x

/-- The spectral coordinate e is measured relative to the input center.
G is any total extension of the centered generator from its domain.
Only its values on domain vectors enter the commutator calculation. -/
def OnDomain (Φ : Coordinates μ) (e : Ω → ℝ) (G : Signal → Signal)
    (u : Signal) : Prop :=
  ∀ᵐ x ∂μ, Φ (G u) x = (e x : ℂ) * Φ u x

def clipped (e : Ω → ℝ) (r : ℝ) (x : Ω) : ℂ :=
  if |e x| ≤ r then (e x : ℂ) else 0

def phase (E : Ω → ℝ) (t h : ℝ) (x : Ω) : ℂ :=
  Complex.exp (((-t * E x / h : ℝ) : ℂ) * Complex.I)

/-- Left and right actions are kept in their original order. The input
cutoff will be imposed only after forming the iterated commutator. -/
def ad (G : Signal → Signal) (A : Op) : ℕ → Signal → Signal
  | 0, u => A u
  | j+1, u => G (ad G A j u) - ad G A j (G u)

theorem mult_bound {Φ : Coordinates μ} {m : Ω → ℂ} {A : Op}
    (rep : Mult Φ m A) {D : ℝ} (hD : 0 ≤ D) (hm : ∀ x, ‖m x‖ ≤ D) :
    ‖A‖ ≤ D := by
  refine A.opNorm_le_bound hD ?_
  intro u
  have h : ‖Φ (A u)‖ ≤ ‖(D : ℂ) • Φ u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [rep u, Lp.coeFn_smul (D : ℂ) (Φ u)] with x hx hs
    rw [hx, hs, Pi.smul_apply, norm_mul, norm_smul, Complex.norm_of_nonneg hD]
    exact mul_le_mul_of_nonneg_right (hm x) (norm_nonneg _)
  rwa [norm_smul, Complex.norm_of_nonneg hD, Φ.norm_map, Φ.norm_map] at h

theorem clipped_bound {Φ : Coordinates μ} {e : Ω → ℝ} {Q : Op} {r : ℝ}
    (hr : 0 ≤ r) (rep : Mult Φ (clipped e r) Q) : ‖Q‖ ≤ r := by
  refine mult_bound rep hr ?_
  intro x
  by_cases hx : |e x| ≤ r
  · simpa only [clipped, if_pos hx, Complex.norm_real, Real.norm_eq_abs] using hx
  · simp [clipped, hx, hr]

/-- The right action of the unbounded generator on the low window
factors through a bounded multiplier of norm at most r. -/
theorem right_action {Φ : Coordinates μ} {e : Ω → ℝ} {m : Ω → ℂ}
    {G : Signal → Signal} {L Q : Op} {r : ℝ}
    (lo : Mult Φ m L) (clip : Mult Φ (clipped e r) Q)
    (supp : ∀ x, r < |e x| → m x = 0)
    (dom : ∀ f, OnDomain Φ e G (L f)) (f : Signal) :
    G (L f) = L (Q f) := by
  apply Φ.injective
  apply Lp.ext
  filter_upwards [dom f, lo f, lo (Q f), clip f] with x hG hL hL' hQ
  rw [hG, hL, hL', hQ]
  by_cases hx : |e x| ≤ r
  · rw [clipped, if_pos hx]
    ring
  · rw [supp x (lt_of_not_ge hx), zero_mul, mul_zero, zero_mul]

/-- The output multiplier may occupy either or both of the exterior
components of the real spectral line. -/
theorem exterior_lower {Φ : Coordinates μ} {e : Ω → ℝ} {b : Ω → ℂ}
    {G : Signal → Signal} {H : Op} {R : ℝ} (hR : 0 ≤ R)
    (hi : Mult Φ b H) (supp : ∀ x, |e x| < R → b x = 0)
    {u : Signal} (dom : OnDomain Φ e G u) :
    ‖(R : ℂ) • H u‖ ≤ ‖H (G u)‖ := by
  rw [← Φ.norm_map ((R : ℂ) • H u), ← Φ.norm_map (H (G u)), map_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_smul (R : ℂ) (Φ (H u)), hi u, hi (G u), dom]
    with x hs hu hg he
  rw [hs, Pi.smul_apply, hu, hg, he]
  by_cases hx : |e x| < R
  · simp [supp x hx]
  · rw [norm_smul, Complex.norm_of_nonneg hR, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |e x| * (‖b x‖ * ‖Φ u x‖) :=
        mul_le_mul_of_nonneg_right (le_of_not_gt hx) (by positivity)
      _ = _ := by ring

/-- Actual oscillatory phase, with no time discretization. Only its
unit modulus and its common spectral coordinates with the test matter. -/
theorem phase_test {Φ : Coordinates μ} {E : Ω → ℝ} {b : Ω → ℂ}
    {t h : ℝ} {H U : Op} (hi : Mult Φ b H) (evolve : Mult Φ (phase E t h) U)
    (f : Signal) : ‖H (U f)‖ ≤ ‖H f‖ := by
  rw [← Φ.norm_map (H (U f)), ← Φ.norm_map (H f)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hi (U f), hi f, evolve f] with x hu hf he
  have hmod : ‖phase E t h x‖ = 1 := by
    rw [phase, Complex.norm_exp]
    simp
  simp only [hu, he, hf, norm_mul, hmod, one_mul, le_refl]

/-- Lemma 4.2, energy leakage. Each commutator pays the fixed spectral
distance R-r exactly once. There is no assumption on H ∘ A ∘ L. -/
theorem gap_power {Φ : Coordinates μ} {e E : Ω → ℝ} {m b : Ω → ℂ}
    {G : Signal → Signal} {L H Q A U : Op} {T : ℕ → Op}
    {r R D t h : ℝ} (hr : 0 ≤ r) (gap : r < R) (hD : 0 ≤ D)
    (lo : Mult Φ m L) (hi : Mult Φ b H) (clip : Mult Φ (clipped e r) Q)
    (evolve : Mult Φ (phase E t h) U)
    (inside : ∀ x, r < |e x| → m x = 0) (outside : ∀ x, |e x| < R → b x = 0)
    (bd : ∀ x, ‖b x‖ ≤ D)
    (dom : ∀ f, OnDomain Φ e G (L f))
    (repr : ∀ j f, T j f = ad G A j (L f))
    (rangeDom : ∀ j f, OnDomain Φ e G (T j f)) (n : ℕ) :
    (R-r)^n * ‖H.comp (U.comp (A.comp L))‖ ≤ D * ‖T n‖ := by
  have hr' := hr.trans gap.le
  have hq := clipped_bound hr clip
  have hH := mult_bound hi hD bd
  let F := fun j => H.comp (T j)
  have hstep (j : ℕ) : (R-r) * ‖F j‖ ≤ ‖F (j+1)‖ := by
    have hnorm : ‖(R : ℂ) • F j‖ ≤ ‖F (j+1)‖ + ‖F j‖ * r := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
      intro f
      have hid : H (G (T j f)) = F (j+1) f + F j (Q f) := by
        change H (G (T j f)) = H (T (j+1) f) + H (T j (Q f))
        rw [← map_add, repr j f, repr (j+1) f, repr j (Q f), ad,
          right_action lo clip inside dom f, sub_add_cancel]
      change ‖(R : ℂ) • H (T j f)‖ ≤ _
      refine (exterior_lower hr' hi outside (rangeDom j f)).trans ?_
      rw [hid, add_mul, mul_assoc]
      exact (norm_add_le _ _).trans (add_le_add ((F (j+1)).le_opNorm f)
        (((F j).le_opNorm (Q f)).trans (mul_le_mul_of_nonneg_left
          ((Q.le_opNorm f).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
          (norm_nonneg _))))
    rw [norm_smul, Complex.norm_of_nonneg hr'] at hnorm
    linarith only [hnorm]
  have hstart : ‖H.comp (U.comp (A.comp L))‖ ≤ ‖F 0‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro f
    change ‖H (U (A (L f)))‖ ≤ _
    refine (phase_test hi evolve _).trans ?_
    have heq : H (A (L f)) = F 0 f := by
      change H (A (L f)) = H (T 0 f)
      rw [repr, ad]
    rw [heq]
    exact (F 0).le_opNorm f
  have hit : ∀ j : ℕ, (R-r)^j * ‖H.comp (U.comp (A.comp L))‖ ≤ ‖F j‖ := by
    intro j
    induction j with
    | zero => simpa only [pow_zero, one_mul] using hstart
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr gap.le)).trans (hstep j)
  exact (hit n).trans ((H.opNorm_comp_le (T n)).trans
    (mul_le_mul_of_nonneg_right hH (norm_nonneg _)))

/-- Lemma 4.2, all real orders. The j-th commutator may have its own
threshold, constant, and a common fixed polynomial loss d. In the dilated
calculus the intended gain α is 1-ρ. The resulting constants precede
the generator, cutoffs, medium, h and continuous propagation time. -/
theorem rapid_window {r R D α d : ℝ} (hr : 0 ≤ r) (gap : r < R)
    (hD : 0 ≤ D) (hα : 0 < α) (cost radius : ℕ → ℝ)
    (hc : ∀ j, 0 ≤ cost j) (hd : ∀ j, 0 < radius j) :
    ∀ M : ℝ, 0 < M → ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∀ t : ℝ,
    ∀ (Φ : Coordinates μ) (E : Ω → ℝ) (center : ℝ) (m b : Ω → ℂ)
      (G : Signal → Signal) (L H Q A U : Op) (T : ℕ → Op),
    let e := fun x => E x - center
    Mult Φ m L → Mult Φ b H → Mult Φ (clipped e r) Q →
    Mult Φ (phase E t h) U →
    (∀ x, r < |e x| → m x = 0) → (∀ x, |e x| < R → b x = 0) →
    (∀ x, ‖b x‖ ≤ D) →
    (∀ f, OnDomain Φ e G (L f)) →
    (∀ j f, T j f = ad G A j (L f)) →
    (∀ j f, OnDomain Φ e G (T j f)) →
    (∀ j, h < radius j → ‖T j‖ ≤ cost j * h ^ ((j : ℝ)*α - d)) →
    ‖H.comp (U.comp (A.comp L))‖ ≤ C * h^M := by
  intro M _
  obtain ⟨n, hn⟩ := exists_nat_gt ((M+d)/α)
  have hpow : M ≤ (n : ℝ)*α - d := by
    linarith only [(div_lt_iff₀ hα).mp hn]
  have hg : 0 < (R-r)^n := pow_pos (sub_pos.mpr gap) _
  have hcost := hc n
  let C := D * cost n / (R-r)^n
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1, min (radius n) 1, by positivity, lt_min (hd n) zero_lt_one, ?_⟩
  intro h hh hs t Φ E center m b G L H Q A U T
  intro e lo hi clip ev inside outside bd dom repr rangeDom comm
  obtain ⟨hs₁, hs₂⟩ := lt_min_iff.mp hs
  have hgap := gap_power hr gap hD lo hi clip ev inside outside bd dom repr rangeDom n
  apply le_of_mul_le_mul_left _ hg
  refine hgap.trans ?_
  calc
    _ ≤ D * (cost n * h ^ ((n : ℝ)*α - d)) :=
      mul_le_mul_of_nonneg_left (comm n hs₁) hD
    _ ≤ D * (cost n * h^M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hh hs₂.le hpow) hcost) hD
    _ = (R-r)^n * (C * h^M) := by
      unfold C
      field_simp [hg.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) hg.le

/-! Moving phase-space cutoffs. Work on the underlying real Hilbert
space for differentiation in time. The states remain complex signals. -/

abbrev ROp := Signal →L[ℝ] Signal

/-- Defect of the Heisenberg transport equation, evaluated only on
vectors where the infinitesimal generator is defined. -/
def defect (G : Signal → Signal) (B dB : ROp) (f : Signal) :=
  dB f + B (G f) - G (B f)

/-- Energy estimate on a closed time interval for an unbounded skew
generator. The proof takes a maximum and never divides by the norm of
the moving state, which may vanish. -/
theorem path_bound {T a b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b)
    (v : ℝ → Signal) (G : Signal → Signal) (F : ℝ → Signal)
    (hv : ∀ s ∈ Set.Icc 0 T, HasDerivAt v (G (v s) + F s) s)
    (skew : ∀ s ∈ Set.Icc 0 T, inner ℝ (v s) (G (v s)) = 0)
    (hin : ‖v 0‖ ≤ a) (hF : ∀ s ∈ Set.Icc 0 T, ‖F s‖ ≤ b) :
    ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ a + 2*T*b := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hin
  have hcont : ContinuousOn (fun s => ‖v s‖) (Set.Icc 0 T) :=
    fun s hs => (hv s hs).continuousAt.norm.continuousWithinAt
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hcont
  intro t ht
  refine (show ‖v t‖ ≤ ‖v u‖ from hmax ht).trans ?_
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]
    exact hin.trans (le_add_of_nonneg_right (by positivity))
  let E := fun s => ‖v s‖^2
  have hsub : Set.Icc 0 u ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl hu.2
  have hder (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      HasDerivAt E (2 * inner ℝ (v s) (F s)) s := by
    have he := (hv s hs).inner ℝ (hv s hs)
    have heq : inner ℝ (G (v s) + F s) (v s) =
        inner ℝ (v s) (G (v s) + F s) := real_inner_comm _ _
    rw [heq, inner_add_right, skew s hs, zero_add, ← two_mul] at he
    simpa only [E, real_inner_self_eq_norm_sq] using he
  have hc : ContinuousOn E (Set.Icc 0 u) :=
    fun s hs => (hder s (hsub hs)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ E (Set.Ioo 0 u) :=
    fun s hs => (hder s (hsub (Set.Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope E h hc hd
  have hs' := hsub (Set.Ioo_subset_Icc_self hs)
  have hinner : inner ℝ (v s) (F s) ≤ ‖v u‖ * b :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul (hmax hs') (hF s hs') (norm_nonneg _) (norm_nonneg _))
  have hsq : E u - E 0 ≤ 2*T*b*‖v u‖ := by
    simp only [slope_def_field, sub_zero, (hder s hs').deriv] at hslope
    calc
      _ = 2 * inner ℝ (v s) (F s) * u := ((eq_div_iff h.ne').mp hslope).symm
      _ ≤ 2 * (‖v u‖ * b) * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner (by norm_num)) h.le
      _ ≤ 2 * (‖v u‖ * b) * T :=
        mul_le_mul_of_nonneg_left hu.2 (by positivity)
      _ = _ := by ring
  change ‖v u‖^2 - ‖v 0‖^2 ≤ _ at hsq
  by_contra! hbad
  have hlarge : a ≤ ‖v u‖ := (le_add_of_nonneg_right (by positivity : 0 ≤ 2*T*b)).trans hbad.le
  have hu' : 0 < ‖v u‖ := lt_of_le_of_lt (by positivity) hbad
  have hp := mul_pos hu' (sub_pos.mpr hbad)
  nlinarith only [hp, hsq, pow_le_pow_left₀ (norm_nonneg _) hin 2,
    mul_le_mul_of_nonneg_left hlarge ha]

/-- The skew part cancels after differentiation. The only remaining
forcing is the true moving commutator acting on the current state. -/
theorem cutoff_derivative (G : Signal → Signal) (u : ℝ → Signal)
    (B : ℝ → ROp) (dB : ROp) (s : ℝ)
    (hu : HasDerivAt u (G (u s)) s) (hb : HasDerivAt B dB s) :
    HasDerivAt (fun t => B t (u t))
      (G (B s (u s)) + defect G (B s) dB (u s)) s := by
  have he := hb.clm_apply hu
  convert he using 1 <;> first | rfl | (unfold defect; abel)

def pathCost (C T : ℝ) : ℕ → ℝ
  | 0 => C
  | j+1 => C + 2*T*(C*pathCost C T j + C)

theorem pathCost_nonneg {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) (j : ℕ) :
    0 ≤ pathCost C T j := by
  induction j with
  | zero => exact hC
  | succ j ih =>
    rw [pathCost]
    positivity

/-- In the case of an initially exterior spectral cutoff followed by an
arbitrary bounded spatial test, derive the required initial smallness
directly from the iterated commutator. This does not require a bound
on the solution at later times. -/
theorem initial_from_gap {Φ : Coordinates μ} {e : Ω → ℝ} {m b : Ω → ℂ}
    {G : Signal → Signal} {L H Q A : Op} {T : ℕ → Op}
    {r R D J c C α h : ℝ} {N : ℕ}
    (hr : 0 ≤ r) (gap : r < R) (hD : 0 ≤ D)
    (lo : Mult Φ m L) (hi : Mult Φ b H) (clip : Mult Φ (clipped e r) Q)
    (inside : ∀ x, r < |e x| → m x = 0) (outside : ∀ x, |e x| < R → b x = 0)
    (bd : ∀ x, ‖b x‖ ≤ D)
    (dom : ∀ f, OnDomain Φ e G (L f))
    (repr : ∀ j f, T j f = ad G A j (L f))
    (rangeDom : ∀ j f, OnDomain Φ e G (T j f))
    (W : ROp) (hW : ‖W‖ ≤ J)
    (hh : 0 < h) (hcomm : ‖T N‖ ≤ c*h^((N : ℝ)*α))
    (budget : J * D * c ≤ (R-r)^N * C) :
    ‖(W.comp (H.restrictScalars ℝ)).comp ((A.comp L).restrictScalars ℝ)‖ ≤
      C*h^((N : ℝ)*α) := by
  let I := ContinuousLinearMap.id ℂ Signal
  have hid : Mult Φ (phase e 0 h) I := by
    intro f
    filter_upwards with x
    simp [phase, I]
  have step := gap_power hr gap hD lo hi clip hid inside outside bd dom repr rangeDom N
  let X := H.comp (I.comp (A.comp L))
  have hX : ‖(W.comp (H.restrictScalars ℝ)).comp ((A.comp L).restrictScalars ℝ)‖ ≤
      ‖W‖ * ‖X‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro f
    rw [mul_assoc]
    exact (W.le_opNorm (X f)).trans (mul_le_mul_of_nonneg_left
      (X.le_opNorm f) (norm_nonneg _))
  have hJ : 0 ≤ J := (norm_nonneg _).trans hW
  have hg := pow_pos (sub_pos.mpr gap) N
  refine hX.trans ?_
  apply le_of_mul_le_mul_left _ hg
  calc
    _ = ‖W‖ * ((R-r)^N * ‖X‖) := by ring
    _ ≤ J * (D * ‖T N‖) := mul_le_mul hW step (by positivity) hJ
    _ ≤ J * (D * (c*h^((N : ℝ)*α))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomm hD) hJ
    _ = (J * D * c) * h^((N : ℝ)*α) := by ring
    _ ≤ (R-r)^N * C * h^((N : ℝ)*α) :=
      mul_le_mul_of_nonneg_right budget (by positivity)
    _ = _ := by ring

/-- Lemma 4.2, local-to-global propagation. B j is the enlarged cutoff
at level j, B (j+1) the narrower one. The two error terms are estimates
for the instantaneous commutator on the domain, before propagation.
No spacetime norm bound on the propagated cutoffs is supplied. -/
theorem moving_chain (N : ℕ) {T h α C Z : ℝ}
    (hT : 0 ≤ T) (hh : 0 < h) (hsmall : h ≤ 1) (hα : 0 < α)
    (hc : 0 ≤ C) (hz : 0 ≤ Z)
    (G : Signal → Signal) (Dom : Set Signal)
    (skew : ∀ f ∈ Dom, inner ℝ f (G f) = 0)
    (u : ℝ → Signal) (B dB : ℕ → ℝ → ROp)
    (du : ∀ t ∈ Set.Icc 0 T, HasDerivAt u (G (u t)) t)
    (dom : ∀ t ∈ Set.Icc 0 T, u t ∈ Dom)
    (energy : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ Z)
    (base : ∀ t ∈ Set.Icc 0 T, ‖B 0 t‖ ≤ C)
    (initial : ∀ j < N, ‖B (j+1) 0 (u 0)‖ ≤ C * h ^ ((N : ℝ)*α) * Z)
    (diff : ∀ j < N, ∀ t ∈ Set.Icc 0 T, HasDerivAt (B (j+1)) (dB (j+1) t) t)
    (pres : ∀ j < N, ∀ t ∈ Set.Icc 0 T, ∀ f ∈ Dom, B (j+1) t f ∈ Dom)
    (localized : ∀ j < N, ∀ t ∈ Set.Icc 0 T, ∃ D R : ROp,
      ‖D‖ ≤ C*h^α ∧ ‖R‖ ≤ C*h^((N : ℝ)*α) ∧
      ∀ f ∈ Dom, defect G (B (j+1) t) (dB (j+1) t) f = D (B j t f) + R f) :
    ∀ j ≤ N, ∀ t ∈ Set.Icc 0 T,
      ‖B j t (u t)‖ ≤ pathCost C T j * h^((j : ℝ)*α) * Z := by
  intro j
  induction j with
  | zero =>
    intro _ t ht
    simp only [pathCost, Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one]
    exact ((B 0 t).le_opNorm (u t)).trans
      (mul_le_mul (base t ht) (energy t ht) (norm_nonneg _) hc)
  | succ j ih =>
    intro hj
    have hlt : j < N := hj
    have hprev := ih (Nat.le_of_lt hlt)
    have hpow : h ^ ((N : ℝ)*α) ≤ h ^ (((j+1 : ℕ) : ℝ)*α) :=
      Real.rpow_le_rpow_of_exponent_ge hh hsmall
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hα.le)
    let p := h ^ (((j+1 : ℕ) : ℝ)*α)
    have hp : 0 < p := by unfold p; positivity
    have hmul : h^α * h^((j : ℝ)*α) = p := by
      unfold p
      rw [← Real.rpow_add hh, Nat.cast_succ]
      congr 1
      ring
    let F := fun t => defect G (B (j+1) t) (dB (j+1) t) (u t)
    have hK := pathCost_nonneg hc hT j
    have herr : C*h^((N : ℝ)*α)*Z ≤ C*p*Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) hz
    have hf (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
        ‖F s‖ ≤ (C*pathCost C T j + C) * p * Z := by
      obtain ⟨D,R,hD,hR,hf⟩ := localized j hlt s hs
      have h₁ := (D.le_opNorm (B j s (u s))).trans
        (mul_le_mul hD (hprev s hs) (norm_nonneg _) (by positivity))
      have h₂ := (R.le_opNorm (u s)).trans
        ((mul_le_mul hR (energy s hs) (norm_nonneg _) (by positivity)).trans herr)
      unfold F
      rw [hf (u s) (dom s hs)]
      refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
      calc
        _ = (C*pathCost C T j) * (h^α * h^((j : ℝ)*α)) * Z + C*p*Z := by ring
        _ = _ := by rw [hmul]; ring
    have he := path_bound hT (by positivity : 0 ≤ (C*pathCost C T j + C) * p * Z)
      (fun t => B (j+1) t (u t)) G F
      (fun s hs => cutoff_derivative G u _ _ s (du s hs) (diff j hlt s hs))
      (fun s hs => skew _ (pres j hlt s hs _ (dom s hs)))
      ((initial j hlt).trans herr) hf
    intro t ht
    exact (he t ht).trans_eq (by rw [pathCost]; unfold p; ring)

/-- Lemma 4.2, uniform cost for a full time interval. Choose the depth
before any of the derivative constants at that depth are fixed. The
speed may be negative, covering the reversed flow with its own generator.
P includes the input preparation. The norm here is on real-linear
operators on complex L², so complex-linear cutoffs can be restricted
to real scalars without changing the underlying vector norm. -/
theorem moving_all_orders {T α : ℝ} (hT : 0 ≤ T) (hα : 0 < α) :
    ∀ M : ℝ, 0 < M → ∃ N : ℕ, 0 < N ∧ ∀ C : ℝ, 1 ≤ C →
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (Φ : Coordinates μ) (E : Ω → ℝ) (speed : ℝ) (U : ℝ → Op)
      (G : Signal → Signal) (Dom : Set Signal) (P : Op) (B dB : ℕ → ℝ → ROp),
    (∀ t ∈ Set.Icc 0 T, Mult Φ (phase E (speed*t) h) (U t)) →
    (∀ f ∈ Dom, inner ℝ f (G f) = 0) →
    ‖P‖ ≤ C →
    (∀ f : Signal, ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s => U s (P f)) (G (U t (P f))) t) →
    (∀ f : Signal, ∀ t ∈ Set.Icc 0 T, U t (P f) ∈ Dom) →
    (∀ t ∈ Set.Icc 0 T, ‖B 0 t‖ ≤ C) →
    (∀ j < N, ‖(B (j+1) 0).comp (P.restrictScalars ℝ)‖ ≤ C*h^((N : ℝ)*α)) →
    (∀ j < N, ∀ t ∈ Set.Icc 0 T, HasDerivAt (B (j+1)) (dB (j+1) t) t) →
    (∀ j < N, ∀ t ∈ Set.Icc 0 T, ∀ f ∈ Dom, B (j+1) t f ∈ Dom) →
    (∀ j < N, ∀ t ∈ Set.Icc 0 T, ∃ D R : ROp,
      ‖D‖ ≤ C*h^α ∧ ‖R‖ ≤ C*h^((N : ℝ)*α) ∧
      ∀ f ∈ Dom, defect G (B (j+1) t) (dB (j+1) t) f = D (B j t f) + R f) →
    ∀ t ∈ Set.Icc 0 T, ‖(B N t).comp (((U t).comp P).restrictScalars ℝ)‖ ≤ K*h^M := by
  intro M hM
  obtain ⟨N, hN⟩ := exists_nat_gt (M/α)
  have hn : 0 < N := by exact_mod_cast (lt_trans (div_pos hM hα) hN)
  have hexp : M ≤ (N : ℝ)*α := ((div_lt_iff₀ hα).mp hN).le
  refine ⟨N, hn, ?_⟩
  intro C hC
  have hc := zero_le_one.trans hC
  have hK := pathCost_nonneg hc hT N
  refine ⟨pathCost C T N * C + 1, by positivity, ?_⟩
  intro h hh hsmall Φ E speed U G Dom P B dB ev skew hP deriv dom base init diff pres loc t ht
  have hz (f : Signal) : U 0 f = f := by
    apply Φ.injective
    apply Lp.ext
    filter_upwards [ev 0 ⟨le_rfl, hT⟩ f] with x hx
    rw [hx]
    simp [phase]
  have hU (s : ℝ) (hs : s ∈ Set.Icc 0 T) : ‖U s‖ ≤ 1 := by
    apply mult_bound (ev s hs) zero_le_one
    intro x
    rw [phase, Complex.norm_exp]
    simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro f
  have energy (s : ℝ) (hs : s ∈ Set.Icc 0 T) : ‖U s (P f)‖ ≤ C * ‖f‖ := by
    calc
      _ ≤ ‖U s‖ * ‖P f‖ := (U s).le_opNorm _
      _ ≤ 1 * ‖P f‖ := mul_le_mul_of_nonneg_right (hU s hs) (norm_nonneg _)
      _ ≤ C * ‖f‖ := by
        rw [one_mul]
        exact (P.le_opNorm f).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  have initial (j : ℕ) (hj : j < N) :
      ‖B (j+1) 0 (U 0 (P f))‖ ≤ C*h^((N : ℝ)*α) * (C * ‖f‖) := by
    rw [hz]
    exact (((B (j+1) 0).comp (P.restrictScalars ℝ)).le_opNorm f).trans
      (mul_le_mul (init j hj) (le_mul_of_one_le_left (norm_nonneg _) hC)
        (norm_nonneg _) (by positivity))
  have he := moving_chain N hT hh hsmall hα hc (by positivity : 0 ≤ C*‖f‖)
    G Dom skew (fun s => U s (P f)) B dB (deriv f) (dom f)
    energy base initial diff pres loc N le_rfl t ht
  refine he.trans ?_
  calc
    _ = (pathCost C T N * C) * h^((N : ℝ)*α) * ‖f‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
      (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_le_rpow_of_exponent_ge hh hsmall hexp)
      (by positivity) (by positivity)) (norm_nonneg _)

#print axioms mult_bound
#print axioms clipped_bound
#print axioms right_action
#print axioms exterior_lower
#print axioms phase_test
#print axioms gap_power
#print axioms rapid_window
#print axioms path_bound
#print axioms cutoff_derivative
#print axioms pathCost_nonneg
#print axioms initial_from_gap
#print axioms moving_chain
#print axioms moving_all_orders

end Helmholtz.Nontrapping.WindowCommutators
end
