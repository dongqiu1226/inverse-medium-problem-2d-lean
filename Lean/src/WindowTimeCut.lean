import WindowStone

/-!
Section 4, Lemmas 4.2–4.3. Uniform estimates for compact pieces of
the resolvent time integral. Class C. Exact source lines remain to be
checked. The endpoint term is kept separate throughout.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {σ h k ε Λ : ℝ}
variable {U : ℝ → Op} {Q : Op}

/-- A bounded observation is taken after the integral. Its passage
through the integral uses the integrability proved from the band. -/
theorem observed_piece {f : Signal} (Y : Op)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ E Λ f) (k ε : ℝ) {a b : ℝ} (hab : a ≤ b) :
    Y (timePiece U σ h k ε a b f) =
      ∫ t in a..b, Y (drive U σ h k ε f t) := by
  have hi := ((drive_continuous ev clip hΛ hf k ε).intervalIntegrable (μ := volume) a b).1
  rw [timePiece, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact ((Y.restrictScalars ℝ).integral_comp_comm hi).symm

theorem observed_drive {f : Signal} (Y : Op)
    (hσ : |σ| = 1) (hh : 0 < h) (he : 0 ≤ ε) (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Y (drive U σ h k ε f t)‖ ≤ h⁻¹ * ‖Y (U t f)‖ := by
  have hd : ‖damp σ h k ε t‖ ≤ 1 := by
    rw [damp_norm hσ, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  rw [drive, wave, map_smul, map_smul, norm_smul, norm_smul, rate_norm hσ hh]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hd)
    (inv_nonneg.mpr hh.le)

/-- Transfer a moving-cutoff bound to a fixed complex-linear observation.
The second term is a static cutoff error on arbitrary input vectors. -/
theorem observe_cutoff (Y : Op) (B : ROp) (u f : Signal) {C K p : ℝ}
    (hc : 0 ≤ C) (hp : 0 ≤ p) (hy : ‖Y‖ ≤ C)
    (hu : ‖u‖ ≤ C*‖f‖) (hb : ‖B u‖ ≤ K*p*‖f‖)
    (static : ∀ v : Signal, ‖Y v - Y (B v)‖ ≤ C*p*‖v‖) :
    ‖Y u‖ ≤ (C*K + C*C)*p*‖f‖ := by
  have h₁ := (Y.le_opNorm (B u)).trans
    (mul_le_mul hy hb (norm_nonneg _) hc)
  have h₂ := (static u).trans (mul_le_mul_of_nonneg_left hu (mul_nonneg hc hp))
  calc
    _ = ‖Y (B u) + (Y u - Y (B u))‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Integrate a uniform estimate on a separated interval. The loss 1/h
is explicitly paid with one extra power of h. -/
theorem integrate_separated {a b M C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hσ : |σ| = 1) (hh : 0 < h) (he : 0 ≤ ε)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    {u : Signal} (hu : InBand Φ E Λ u) (Y : Op) (f : Signal) (k : ℝ)
    (separated : ∀ t ∈ Set.Icc a b, ‖Y (U t u)‖ ≤ C*h^(M+1)*‖f‖) :
    ‖Y (timePiece U σ h k ε a b u)‖ ≤ (C*h^M*‖f‖)*(b-a) := by
  rw [observed_piece Y ev clip hΛ hu k ε hab]
  have hbound : ∀ t ∈ Set.uIcc a b, ‖Y (drive U σ h k ε u t)‖ ≤ C*h^M*‖f‖ := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    refine (observed_drive Y hσ hh he k (ha.trans ht.1)).trans ?_
    refine (mul_le_mul_of_nonneg_left (separated t ht) (inv_nonneg.mpr hh.le)).trans_eq ?_
    rw [Real.rpow_add hh, Real.rpow_one]
    field_simp [hh.ne'] <;> ring
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => hbound t (Set.uIoc_subset_uIcc ht))


/-- Lemmas 4.2–4.3. One fixed depth works for all media and all
subintervals of [0,T]. The observation test below is independent of the
evolution, and no propagation estimate is assumed. -/
theorem separated_piece {T α : ℝ} (hT : 0 ≤ T) (hα : 0 < α) :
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
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
    ∀ Y : Op, ‖Y‖ ≤ C →
    (∀ t ∈ Set.Icc a b, ∀ v : Signal,
      ‖Y v - Y (B N t v)‖ ≤ C*h^(M+1)*‖v‖) →
    |speed| = 1 → ∀ k ε : ℝ, 0 ≤ ε → ∀ f : Signal,
      ‖Y (timePiece U speed h k ε a b (L (A f)))‖ ≤ K*h^M*‖f‖ := by
  intro M hM
  obtain ⟨N, hn, cost⟩ := propagation_from_phase (μ := μ) hT hα (M+1) (by positivity)
  refine ⟨N, hn, ?_⟩
  intro C hC
  have hc := zero_le_one.trans hC
  obtain ⟨K, hK, prop⟩ := cost C hC
  let W := C*K + C*C
  have hw : 0 ≤ W := by unfold W; positivity
  refine ⟨W*T + 1, by positivity, ?_⟩
  intro h hh hs Φ E speed U Λ D Q L A m B dB hΛ hD ev clip low hm mb hA base init diff pres loc
  intro a b ha hab hb Y hY static hσ k ε he f
  have hprop := prop h hh hs Φ E speed U Λ D Q L A m B dB hΛ hD ev clip low hm mb hA
    base init diff pres loc
  have hwnd := prepared_in_band low hm A f
  have hP : ‖L.comp A‖ ≤ C :=
    (L.opNorm_comp_le A).trans ((mul_le_mul_of_nonneg_right
      (mult_bound low hD mb) (norm_nonneg _)).trans hA)
  have obs (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ‖Y (U t (L (A f)))‖ ≤ W*h^(M+1)*‖f‖ := by
    have htime : t ∈ Set.Icc 0 T := ⟨ha.trans ht.1, ht.2.trans hb⟩
    have hu : ‖U t (L (A f))‖ ≤ C*‖f‖ := by
      rw [evolution_norm ev]
      exact ((L.comp A).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
    have hbt : ‖B N t (U t (L (A f)))‖ ≤ K*h^(M+1)*‖f‖ :=
      (((B N t).comp (((U t).comp (L.comp A)).restrictScalars ℝ)).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (hprop t htime) (norm_nonneg _))
    exact observe_cutoff Y (B N t) _ f hc (by positivity) hY hu hbt (static t ht)
  refine (integrate_separated ha hab hσ hh he ev clip hΛ hwnd Y f k obs).trans ?_
  calc
    _ ≤ (W*h^M*‖f‖)*T :=
      mul_le_mul_of_nonneg_left ((sub_le_self b ha).trans hb) (by positivity)
    _ = W*T*h^M*‖f‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) (norm_nonneg _)


/-- Extract the real damping factor without discarding the phase.
In particular the resulting estimate is independent of the central energy. -/
theorem damp_factor (hσ : |σ| = 1) (h k ε t : ℝ) :
    damp σ h k ε t = (Real.exp (-(ε*t/h)) : ℂ) * damp σ h k 0 t := by
  have hs : (σ : ℂ)^2 = 1 := by
    have : σ^2 = 1 := by rw [← sq_abs, hσ, one_pow]
    exact_mod_cast this
  have hz : -rate σ h * pole σ k ε =
      -rate σ h * pole σ k 0 + ((-ε/h : ℝ) : ℂ) := by
    calc
      _ = -rate σ h * pole σ k 0 +
          ((σ : ℂ)^2 * (ε : ℂ) / (h : ℂ)) * Complex.I^2 := by
        unfold rate pole
        push_cast
        ring
      _ = _ := by rw [hs, Complex.I_sq]; push_cast; ring
  rw [damp, damp, hz, Complex.ofReal_exp, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

theorem drive_difference (hσ : |σ| = 1) (hh : 0 < h) (he : 0 ≤ ε)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (k : ℝ) (f : Signal) {t : ℝ} (ht : 0 ≤ t) :
    ‖drive U σ h k ε f t - drive U σ h k 0 f t‖ ≤ (ε*t/h)*(h⁻¹*‖f‖) := by
  let q := Real.exp (-(ε*t/h))
  have hq : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hdiff : |q-1| ≤ ε*t/h := by
    rw [abs_of_nonpos (sub_nonpos.mpr hq)]
    unfold q
    linarith only [Real.add_one_le_exp (-(ε*t/h))]
  have hid : drive U σ h k ε f t - drive U σ h k 0 f t =
      (((q-1 : ℝ) : ℂ)) • drive U σ h k 0 f t := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    apply congrArg (fun y => y - drive U σ h k 0 f t)
    unfold drive wave q
    rw [damp_factor hσ h k ε t, mul_smul, smul_comm (-rate σ h)]
  have hnorm : ‖drive U σ h k 0 f t‖ = h⁻¹ * ‖f‖ := by
    rw [drive, wave, norm_smul, rate_norm hσ hh, norm_smul, damp_norm hσ,
      evolution_norm ev]
    simp
  rw [hid, norm_smul, Complex.norm_real, Real.norm_eq_abs, hnorm]
  exact mul_le_mul_of_nonneg_right hdiff (by positivity)

/-- Removing damping on a compact time interval incurs a uniform cost
ε T²/h². This only concerns the integral over [0,T]. -/
theorem remove_damping {f : Signal} (hσ : |σ| = 1) (hh : 0 < h) (he : 0 ≤ ε)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ E Λ f) (k : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ‖timePiece U σ h k ε 0 T f - timePiece U σ h k 0 0 T f‖ ≤
      ε*T^2/h^2 * ‖f‖ := by
  have h₁ := (drive_continuous ev clip hΛ hf k ε).intervalIntegrable (μ := volume) 0 T
  have h₂ := (drive_continuous ev clip hΛ hf k 0).intervalIntegrable (μ := volume) 0 T
  have bd : ∀ t ∈ Set.uIcc 0 T,
      ‖drive U σ h k ε f t - drive U σ h k 0 f t‖ ≤ (ε*T/h)*(h⁻¹*‖f‖) := by
    rw [Set.uIcc_of_le hT]
    intro t ht
    refine (drive_difference hσ hh he ev k f ht.1).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 he) hh.le)
      (by positivity)
  unfold timePiece
  rw [← intervalIntegral.integral_sub h₁ h₂]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => bd t (Set.uIoc_subset_uIcc ht))).trans_eq ?_
  rw [sub_zero, abs_of_nonneg hT]
  field_simp [hh.ne'] <;> ring

/-- Exact bookkeeping of the three pieces. Only the intermediate time
piece invokes separated propagation. The term at T remains visible. -/
theorem truncated_error {R : Op} {f : Signal}
    (hσ : |σ| = 1) (hh : 0 < h) (he : 0 < ε)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (rep : Mult Φ (symbol E σ k ε) R)
    (hf : InBand Φ E Λ f) (Y : Op) {a : ℝ} (ha : 0 ≤ a) (T : ℝ) :
    ‖Y (R f - wave U σ h k ε (R f) T - timePiece U σ h k 0 0 a f)‖ ≤
      ‖Y (timePiece U σ h k ε a T f)‖ + ‖Y‖*(ε*a^2/h^2 * ‖f‖) := by
  have hsplit : R f - wave U σ h k ε (R f) T = timePiece U σ h k ε 0 T f :=
    sub_eq_iff_eq_add.mpr (finite_time hσ he ev clip hΛ rep hf T)
  have hc := drive_continuous ev clip hΛ hf k ε
  have hadd : timePiece U σ h k ε 0 a f + timePiece U σ h k ε a T f =
      timePiece U σ h k ε 0 T f :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a T)
  rw [hsplit, ← hadd, add_comm, add_sub_assoc, map_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((Y.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (remove_damping hσ hh he.le ev clip hΛ hf k ha) (norm_nonneg _))))

#print axioms observed_piece
#print axioms observed_drive
#print axioms observe_cutoff
#print axioms integrate_separated
#print axioms separated_piece
#print axioms damp_factor
#print axioms drive_difference
#print axioms remove_damping
#print axioms truncated_error

end Helmholtz.Nontrapping.WindowCommutators.Stone
end
