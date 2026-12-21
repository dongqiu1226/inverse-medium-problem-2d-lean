import Mathlib

/-!
Section 6, lines 2281–2312 of the cfca6635 manuscript. The spaces may be
the underlying real normed spaces of complex-valued fields for one direction,
or Hilbert–Schmidt fields with the resolvent acting by left composition.
The only operator identity used below is the local resolvent identity for
a *linear* perturbation. No derivatives of the perturbed family are inputs.

In the application A(t) = G_t Q_N and v(t) = V_t. The unscaled free
term and the multiplier n₀−1 are denoted by u and M. The linear map B in
the last two lemmas includes the fixed test field, the factor Q_N, and
the Fourier normalization in (bilin). The real parameter t is b.
-/
noncomputable section
namespace Helmholtz.Instability.Original
open Filter Set
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Paper 2286–2292, C. At a single base point, local absorption and the
difference quotient give the derivative without assuming continuity of f. -/
theorem local_slope (f : ℝ → X) (b : ℝ) (T : X → X)
    (hT : Continuous T) {C : ℝ} (hc : 0 ≤ C) (bound : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    (step : ∀ᶠ s in 𝓝 b, f s - f b = (s-b) • T (f s)) :
    HasDerivAt f (T (f b)) b := by
  have cont : ContinuousAt f b := by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    have hsmall : ∀ᶠ s : ℝ in 𝓝 b, ‖s-b‖ * C < 1/2 := by
      have h : Continuous (fun s : ℝ => ‖s-b‖ * C) := by fun_prop
      exact (h.tendsto b).eventually (gt_mem_nhds (by norm_num))
    have htiny : ∀ᶠ s : ℝ in 𝓝 b, ‖s-b‖ * C * (2 * ‖f b‖) < ε := by
      have h : Continuous (fun s : ℝ => ‖s-b‖ * C * (2 * ‖f b‖)) := by fun_prop
      exact (h.tendsto b).eventually (gt_mem_nhds (by simpa using hε))
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp (step.and (hsmall.and htiny))
    refine ⟨δ,hδ,?_⟩
    intro s hs
    obtain ⟨he,hs₀,hs₁⟩ := hball hs
    have hd : ‖f s - f b‖ ≤ ‖s-b‖ * C * ‖f s‖ := by
      rw [he, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)
    have hle : ‖f s‖ ≤ 2 * ‖f b‖ := by
      have aux := hd.trans (mul_le_mul_of_nonneg_right hs₀.le (norm_nonneg _))
      linarith [norm_sub_norm_le (f s) (f b)]
    rw [dist_eq_norm]
    exact (hd.trans (mul_le_mul_of_nonneg_left hle (by positivity))).trans_lt hs₁
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht : Tendsto (fun s => T (f s)) (𝓝[≠] b) (𝓝 (T (f b))) :=
    ((hT.tendsto _).comp cont).mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [step.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hn
  have hne : s - b ≠ 0 := sub_ne_zero.mpr (show s ≠ b from hn)
  rw [slope_def_module, hs, inv_smul_smul₀ hne]

variable {U : Set ℝ} {A : ℝ → X →L[ℝ] X} {v : ℝ → X}

def iterateField (A : ℝ → X →L[ℝ] X) (v : ℝ → X) : ℕ → ℝ → X
  | 0 => v
  | n+1 => fun t => A t (iterateField A v n t)

/-- Paper 2292, C. The left action has the exact order (G_b Q_N)^n V_b. -/
theorem iterate_eq (n : ℕ) (t : ℝ) :
    iterateField A v n t = ((A t)^n) (v t) := by
  induction n with
  | zero => simp [iterateField]
  | succ n ih =>
    change A t (iterateField A v n t) = _
    rw [ih, pow_succ']
    rfl

/-- Paper 2286–2292, C. Distinct insertions produced by the derivative
are equal by associativity, without commuting G with Q. -/
theorem iterate_slope (hU : IsOpen U)
    (hA : ∀ b ∈ U, ∀ s ∈ U, A s - A b = (s-b) • (A b).comp (A s))
    (hv : ∀ b ∈ U, ∀ s ∈ U, v s - v b = (s-b) • A b (v s))
    (n : ℕ) {b : ℝ} (hb : b ∈ U) :
    HasDerivAt (iterateField A v n) ((n+1 : ℝ) • iterateField A v (n+1) b) b := by
  induction n with
  | zero =>
    have hd := local_slope v b (A b) (A b).continuous (norm_nonneg _) (A b).le_opNorm
      (by filter_upwards [hU.mem_nhds hb] with s hs using hv b hb s hs)
    simpa only [iterateField, Nat.cast_zero, zero_add, one_smul] using hd
  | succ n ih =>
    have hd : HasDerivAt A ((A b).comp (A b)) b := by
      apply local_slope A b (fun T => (A b).comp T)
        (continuous_id.const_clm_comp (A b)) (norm_nonneg (A b))
        (fun T => (A b).opNorm_comp_le T)
      filter_upwards [hU.mem_nhds hb] with s hs using hA b hb s hs
    have h := hd.clm_apply ih
    rw [ContinuousLinearMap.comp_apply, map_smul] at h
    rw [Nat.cast_succ]
    change HasDerivAt (fun s => A s (iterateField A v n s))
      (((n : ℝ) + 1 + 1) • A b (A b (iterateField A v n b))) b
    rw [add_smul, one_smul, add_comm (_ • _)]
    exact h

/-- Paper 2286–2292, C. All jets follow from differences on a neighborhood,
also when the requested evaluation point is the endpoint of a smaller window. -/
theorem field_jet (hU : IsOpen U)
    (hA : ∀ b ∈ U, ∀ s ∈ U, A s - A b = (s-b) • (A b).comp (A s))
    (hv : ∀ b ∈ U, ∀ s ∈ U, v s - v b = (s-b) • A b (v s))
    (n : ℕ) {b : ℝ} (hb : b ∈ U) :
    iteratedDeriv n v b = (n.factorial : ℝ) • iterateField A v n b := by
  induction n generalizing b with
  | zero => simp [iterateField]
  | succ n ih =>
    have hd := (iterate_slope hU hA hv n hb).const_smul (n.factorial : ℝ)
    have he : iteratedDeriv n v =ᶠ[𝓝 b] (n.factorial : ℝ) • iterateField A v n := by
      filter_upwards [hU.mem_nhds hb] with s hs using ih hs
    rw [iteratedDeriv_succ, (hd.congr_of_eventuallyEq he).deriv, smul_smul,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm (n.factorial : ℝ)]

def interaction (G : ℝ → X →L[ℝ] X) (Q : X →L[ℝ] X) (s : ℝ) := (G s).comp Q
def total (G : ℝ → X →L[ℝ] X) (Q M : X →L[ℝ] X) (u : X) (s : ℝ) :=
  u + G s (M u + s • Q u)

/-- Paper 2286–2292, C. Derive both difference identities from the same
resolvent, fixed contrast M and perturbation Q on the fixed disk. -/
theorem field_identities (G : ℝ → X →L[ℝ] X) (Q M : X →L[ℝ] X) (u : X)
    (hG : ∀ b ∈ U, ∀ s ∈ U, ∀ x,
      G s x - G b x = (s-b) • G b (Q (G s x))) :
    (∀ b ∈ U, ∀ s ∈ U, interaction G Q s - interaction G Q b =
      (s-b) • (interaction G Q b).comp (interaction G Q s)) ∧
    (∀ b ∈ U, ∀ s ∈ U, total G Q M u s - total G Q M u b =
      (s-b) • interaction G Q b (total G Q M u s)) := by
  constructor
  · intro b hb s hs
    ext x
    exact hG b hb s hs (Q x)
  · intro b hb s hs
    let z := M u + s • Q u
    have h := hG b hb s hs z
    change (u + G s z) - (u + G b (M u + b • Q u)) =
      (s-b) • G b (Q (u + G s z))
    calc
      _ = (G s z - G b z) + G b (z - (M u + b • Q u)) := by
        rw [map_sub]
        abel
      _ = (s-b) • G b (Q (G s z)) + G b ((s-b) • Q u) := by
        have he : z - (M u + b • Q u) = (s-b) • Q u := by
          dsimp [z]
          rw [sub_smul]
          abel
        rw [h, he]
      _ = _ := by
        rw [map_smul, map_add Q, map_add (G b), smul_add, add_comm]

/-- Paper 2286–2296, C. The bound contains no upper frequency cutoff J.
It applies separately to individual fields and to the Hilbert–Schmidt family. -/
theorem uniform_field_bound (G : ℝ → X →L[ℝ] X) (Q M : X →L[ℝ] X) (u : X)
    (hU : IsOpen U) (hG : ∀ b ∈ U, ∀ s ∈ U, ∀ x,
      G s x - G b x = (s-b) • G b (Q (G s x)))
    {b k D L P V : ℝ} (hb : b ∈ U) (hk : 1 ≤ k) (hd : 0 ≤ D) (hl : 0 ≤ L)
    (hp : 0 ≤ P) (hv : 0 ≤ V)
    (res : ‖G b‖ ≤ D*k) (pert : ‖Q‖ ≤ L) (source : ‖M u + b • Q u‖ ≤ P)
    (free : ‖u‖ ≤ V) (n : ℕ) :
    ‖iteratedDeriv n (total G Q M u) b‖ ≤
      (n.factorial : ℝ) * (D*L)^n * (V+D*P) * k^(n+1) := by
  obtain ⟨ha,ht⟩ := field_identities G Q M u hG
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hbase : ‖total G Q M u b‖ ≤ (V+D*P)*k := by
    refine (norm_add_le _ _).trans ?_
    have hr := (G b).le_opNorm (M u + b • Q u)
    have hz := hr.trans (mul_le_mul res source (norm_nonneg _) (by positivity))
    have h₁ : ‖u‖ ≤ V*k := free.trans (le_mul_of_one_le_right hv hk)
    exact (add_le_add h₁ hz).trans (le_of_eq (by ring))
  have hstep : ‖interaction G Q b‖ ≤ (D*L)*k := by
    refine ((G b).opNorm_comp_le Q).trans ?_
    exact (mul_le_mul res pert (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hn (m : ℕ) : ‖iterateField (interaction G Q) (total G Q M u) m b‖ ≤
      ((D*L)*k)^m * ((V+D*P)*k) := by
    induction m with
    | zero => simpa only [iterateField, pow_zero, one_mul] using hbase
    | succ m ih =>
      rw [iterateField, pow_succ', mul_assoc]
      exact ((interaction G Q b).le_opNorm _).trans
        (mul_le_mul hstep ih (norm_nonneg _) (by positivity))
  rw [field_jet hU ha ht n hb, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hn n) (by positivity : 0 ≤ (n.factorial : ℝ))).trans ?_
  rw [mul_pow, pow_succ]
  exact le_of_eq (by ring)


/-- Paper 2305–2312, C. Differentiate the bilinear measurement in the
real parameter. The number n+1 can be arbitrarily large and is fixed
before the frequency is chosen. No jet of F occurs in the assumptions. -/
theorem measured_jet (hU : IsOpen U)
    (hA : ∀ b ∈ U, ∀ s ∈ U, A s - A b = (s-b) • (A b).comp (A s))
    (hv : ∀ b ∈ U, ∀ s ∈ U, v s - v b = (s-b) • A b (v s))
    (B : X →L[ℝ] Y) (F : ℝ → Y)
    (pair : ∀ t ∈ U, F t = F 0 + t • B (v t))
    (n : ℕ) {b : ℝ} (hb : b ∈ U) :
    iteratedDeriv (n+1) F b = ((n+1).factorial : ℝ) •
      (B (iterateField A v n b) + b • B (iterateField A v (n+1) b)) := by
  let W := fun (j : ℕ) (t : ℝ) => B (iterateField A v j t)
  let R := fun (j : ℕ) (t : ℝ) => W j t + t • W (j+1) t
  have hw (j : ℕ) (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (W j) ((j+1 : ℝ) • W (j+1) t) t := by
    have h := B.hasFDerivAt.comp_hasDerivAt t (iterate_slope hU hA hv j ht)
    rw [map_smul] at h
    exact h
  have hr (j : ℕ) (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (R j) (((j : ℝ)+1+1) • R (j+1) t) t := by
    have h := (hw j t ht).add ((hasDerivAt_id' t).smul (hw (j+1) t ht))
    have he : ((j : ℝ)+1) • W (j+1) t +
        (t • (((↑(j+1 : ℕ) : ℝ)+1) • W (j+1+1) t) + (1 : ℝ) • W (j+1) t) =
        ((j : ℝ)+1+1) • R (j+1) t := by
      unfold R
      rw [Nat.cast_add, Nat.cast_one]
      module
    rw [he] at h
    exact h
  change iteratedDeriv (n+1) F b = ((n+1).factorial : ℝ) • R n b
  induction n generalizing b with
  | zero =>
    have h := ((hasDerivAt_id' b).smul (hw 0 b hb)).const_add (F 0)
    have he : F =ᶠ[𝓝 b] (fun t => F 0 + t • W 0 t) := by
      filter_upwards [hU.mem_nhds hb] with t ht using pair t ht
    have hd : HasDerivAt (fun t => F 0 + t • W 0 t) (R 0 b) b := by
      simpa only [R, Nat.cast_zero, zero_add, one_smul, add_comm] using! h
    rw [iteratedDeriv_one, (hd.congr_of_eventuallyEq he).deriv]
    simp
  | succ n ih =>
    have hd := (hr n b hb).const_smul ((n+1).factorial : ℝ)
    have he : iteratedDeriv (n+1) F =ᶠ[𝓝 b] ((n+1).factorial : ℝ) • R n := by
      filter_upwards [hU.mem_nhds hb] with t ht using ih ht
    rw [iteratedDeriv_succ, (hd.congr_of_eventuallyEq he).deriv, smul_smul,
      Nat.factorial_succ (n+1), Nat.cast_mul, Nat.cast_succ, Nat.cast_succ,
      mul_comm ((n+1).factorial : ℝ)]

/-- Paper 2306–2311, C. At b=0, the positive-order Born coefficient
comes from one measurement insertion and exactly n ordered G₀Q factors. -/
theorem born_at_zero (G : ℝ → X →L[ℝ] X) (Q M : X →L[ℝ] X) (u : X)
    (hU : IsOpen U) (h₀ : (0 : ℝ) ∈ U)
    (hG : ∀ b ∈ U, ∀ s ∈ U, ∀ x,
      G s x - G b x = (s-b) • G b (Q (G s x)))
    (B : X →L[ℝ] Y) (F : ℝ → Y)
    (pair : ∀ t ∈ U, F t = F 0 + t • B (total G Q M u t))
    (n : ℕ) :
    iteratedDeriv (n+1) F 0 =
      ((n+1).factorial : ℝ) • B ((((G 0).comp Q)^n) (total G Q M u 0)) := by
  obtain ⟨ha,ht⟩ := field_identities G Q M u hG
  rw [measured_jet hU ha ht B F pair n h₀, zero_smul, add_zero, iterate_eq]
  rfl

section Disk
open MeasureTheory
open scoped Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def farConstant (k : ℝ) : ℂ :=
  Complex.exp (Complex.I * π / 4) * ((k ^ (3/2 : ℝ) : ℝ) : ℂ) / Real.sqrt (8 * π)

def observation (k : ℝ) (w : Lp ℂ 2 μ) (Q : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ) :
    Lp ℂ 2 μ →L[ℝ] ℂ :=
  ((farConstant k • innerSL ℂ (star w)).restrictScalars ℝ).comp Q

/-- Paper 2306–2311, C. The two complex fields enter bilinearly, including
when Q is initially defined only as a real-linear multiplication operator. -/
theorem observation_eq (k : ℝ) (w x : Lp ℂ 2 μ)
    (Q : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ) (q : Ω → ℝ)
    (hq : ∀ z, ∀ᵐ y ∂μ, Q z y = (q y : ℂ) * z y) :
    observation k w Q x = farConstant k * ∫ y, w y * (q y : ℂ) * x y ∂μ := by
  change farConstant k * inner ℂ (star w) (Q x) = _
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star w, hq x] with y hw hy
  change (star w : Lp ℂ 2 μ) y = star (w y) at hw
  rw [RCLike.inner_apply', hw, ← Complex.star_def, star_star, hy, mul_assoc]

/-- Paper 2306–2311, C. Choose μ as Lebesgue measure restricted to B₁.
For a fixed incident direction, F is measured in the reversed second
direction. The input is the two-medium far-field difference, with the
sign n₀−n_b. The conclusion is its order n+1 derivative at b=0. -/
theorem directional_born (k : ℝ) (w u : Lp ℂ 2 μ)
    (G : ℝ → Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ) (Q M : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ)
    (q : Ω → ℝ) (hq : ∀ z, ∀ᵐ y ∂μ, Q z y = (q y : ℂ) * z y)
    (hU : IsOpen U) (h₀ : (0 : ℝ) ∈ U)
    (hG : ∀ b ∈ U, ∀ s ∈ U, ∀ x,
      G s x - G b x = (s-b) • G b (Q (G s x)))
    (F : ℝ → ℂ)
    (difference : ∀ t ∈ U, F 0 - F t = farConstant k *
      ∫ y, (-((t : ℂ) * q y)) * w y * total G Q M u t y ∂μ)
    (n : ℕ) :
    iteratedDeriv (n+1) F 0 =
      ((n+1).factorial : ℂ) * farConstant k *
        ∫ y, w y * (q y : ℂ) * ((((G 0).comp Q)^n) (total G Q M u 0)) y ∂μ := by
  have pair (t : ℝ) (ht : t ∈ U) :
      F t = F 0 + t • observation k w Q (total G Q M u t) := by
    have he : (∫ y, (-((t : ℂ) * q y)) * w y * total G Q M u t y ∂μ) =
        -(t : ℂ) * ∫ y, w y * (q y : ℂ) * total G Q M u t y ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      ring
    have h := difference t ht
    rw [he] at h
    rw [observation_eq k w _ Q q hq, Complex.real_smul]
    linear_combination -h
  rw [born_at_zero G Q M u hU h₀ hG (observation k w Q) F pair n,
    observation_eq k w _ Q q hq, Complex.real_smul, Complex.ofReal_natCast, mul_assoc]

#print axioms observation_eq
#print axioms directional_born
end Disk

#print axioms local_slope
#print axioms iterate_eq
#print axioms iterate_slope
#print axioms field_jet
#print axioms field_identities
#print axioms uniform_field_bound
#print axioms measured_jet
#print axioms born_at_zero
end Helmholtz.Instability.Original
end
