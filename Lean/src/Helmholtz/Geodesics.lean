import Mathlib
import Helmholtz.GeodesicsAlgebra

/-!
Consequences of the flow laws and of strict convexity, manuscript lines 408–427.
The laws are hypotheses about actual maps. No propagation theorem is assumed
as a Lean axiom. Appendix A enters through the scalar second derivative bound.
-/
noncomputable section
open Set

namespace Helmholtz.Geodesics

/-- Line 414. A reversed coincidence produces a fixed point at the midpoint. -/
theorem midpoint_fixed {Z : Type*} (Φ : ℝ → Z → Z) (ι : Z → Z)
    (add : ∀ s t z, Φ s (Φ t z) = Φ (s + t) z)
    (rev : ∀ s z, Φ s (ι z) = ι (Φ (-s) z))
    {s t : ℝ} {z : Z} (hit : Φ s z = ι (Φ t z)) :
    Φ ((s + t) / 2) z = ι (Φ ((s + t) / 2) z) := by
  have h := congrArg (Φ ((t - s) / 2)) hit
  rw [add, rev, add, show (t - s) / 2 + s = (s + t) / 2 by ring,
    show -((t - s) / 2) + t = (s + t) / 2 by ring] at h
  exact h

/-- Lines 409–416. A positive Hamilton energy precludes reversed momentum. -/
theorem no_reversed_hit {X P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Φ : ℝ → X × P → X × P) (n : X → ℝ)
    (add : ∀ s t z, Φ s (Φ t z) = Φ (s + t) z)
    (rev : ∀ s (z : X × P), Φ s (z.1, -z.2) = ((Φ (-s) z).1, -(Φ (-s) z).2))
    {z : X × P} {E : ℝ} (pos : 0 < E)
    (energy : ∀ u, ‖(Φ u z).2‖ ^ 2 / n (Φ u z).1 = E)
    (s t : ℝ) : Φ s z ≠ ((Φ t z).1, -(Φ t z).2) := by
  intro hit
  have h := midpoint_fixed Φ (fun y => (y.1, -y.2)) add rev hit
  let u := (s + t) / 2
  have hp : (Φ u z).2 = -(Φ u z).2 := congrArg Prod.snd h
  have hz : (2 : ℝ) • (Φ u z).2 = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hp
  have hp0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have he := energy u
  rw [hp0, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at he
  exact pos.ne he

/-- A local MVT estimate, allowing equality of endpoints. -/
theorem slope_lower {a b C : ℝ} {f v : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hv : ∀ x ∈ Ioo a b, HasDerivAt f (v x) x)
    (hl : ∀ x ∈ Ioo a b, C ≤ v x) :
    C * (b - a) ≤ f b - f a := by
  rcases hab.eq_or_lt with h | h
  · simp [h]
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f v h hf hv
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((hl x hx).trans_eq he)

/-- If the derivative increases at rate A, the slope of f - A x²/2
between two points lies between its derivatives at those points. -/
theorem corrected_slope {a b A : ℝ} {f v w : ℝ → ℝ}
    (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (v x) x)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (w x) x)
    (hw : ∀ x ∈ Icc a b, A ≤ w x) :
    (v a - A * a) * (b - a) ≤ (f b - A / 2 * b ^ 2) - (f a - A / 2 * a ^ 2) ∧
    (f b - A / 2 * b ^ 2) - (f a - A / 2 * a ^ 2) ≤ (v b - A * b) * (b - a) := by
  let g (x : ℝ) := f x - A / 2 * x ^ 2
  let d (x : ℝ) := v x - A * x
  have hg (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt g (d x) x := by
    have hp : HasDerivAt (fun y : ℝ => A / 2 * y ^ 2) (A * x) x := by
      have hpow := (hasDerivAt_pow 2 x).const_mul (A / 2)
      norm_num at hpow
      rw [show A / 2 * (2 * x) = A * x by ring] at hpow
      exact hpow
    exact (hf x hx).sub hp
  have mono : MonotoneOn d (Icc a b) := by
    intro x hx y hy hxy
    have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have h := slope_lower (C := A) (f := v) (v := w) hxy
      (fun z hz => (hv z (sub hz)).continuousAt.continuousWithinAt)
      (fun z hz => hv z (sub (Ioo_subset_Icc_self hz)))
      (fun z hz => hw z (sub (Ioo_subset_Icc_self hz)))
    dsimp [d]
    linarith
  rcases hab.eq_or_lt with h | h
  · simp [h]
  obtain ⟨x, hx, hd⟩ := exists_hasDerivAt_eq_slope g d h
    (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
    (fun z hz => hg z (Ioo_subset_Icc_self hz))
  have lo := mono (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self hx) hx.1.le
  have hi := mono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab) hx.2.le
  rw [hd] at lo hi
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp lo, (div_le_iff₀ (sub_pos.mpr h)).mp hi⟩

/-- Lines 417–422. Both half-interval estimates cancel the initial derivative. -/
theorem equal_endpoint_separation {f v w : ℝ → ℝ} {t c E : ℝ} (ht : 0 ≤ t)
    (hf : ∀ x ∈ Icc (-t) t, HasDerivAt f (v x) x)
    (hv : ∀ x ∈ Icc (-t) t, HasDerivAt v (w x) x)
    (hw : ∀ x ∈ Icc (-t) t, 4 * c * E ≤ w x)
    (meet : f (-t) = f t) : 2 * c * E * t ^ 2 ≤ f t - f 0 := by
  have hn := neg_nonpos.mpr ht
  have L : Icc (-t) 0 ⊆ Icc (-t) t := Icc_subset_Icc le_rfl ht
  have R : Icc 0 t ⊆ Icc (-t) t := Icc_subset_Icc hn le_rfl
  have hL := (corrected_slope (f := f) (v := v) (w := w) (A := 4 * c * E) hn
    (fun x hx => hf x (L hx)) (fun x hx => hv x (L hx)) (fun x hx => hw x (L hx))).2
  have hR := (corrected_slope (f := f) (v := v) (w := w) (A := 4 * c * E) ht
    (fun x hx => hf x (R hx)) (fun x hx => hv x (R hx)) (fun x hx => hw x (R hx))).1
  linarith only [hL, hR, meet]

/-- Line 427. A unit speed segment cannot remain in the ball longer than 2M/c. -/
theorem escape_bound {a b c M : ℝ} {v w : ℝ → ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hv : ContinuousOn v (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt v (w x) x)
    (hw : ∀ x ∈ Ioo a b, c ≤ w x)
    (ha : |v a| ≤ M) (hb : |v b| ≤ M) :
    b - a ≤ 2 * M / c := by
  apply (le_div_iff₀ hc).mpr
  linarith [slope_lower hab hv hd hw, (abs_le.mp ha).1, (abs_le.mp hb).2]

#print axioms midpoint_fixed
#print axioms no_reversed_hit
#print axioms slope_lower
#print axioms corrected_slope
#print axioms equal_endpoint_separation
#print axioms escape_bound

/-- Appendix A. Upgrade positivity on tangent vectors to positivity on
all unit vectors of a compact family. Apply this to the unit bundle of
the outer annulus, Q = Hess q and L = dq. -/
theorem rank_one_improvement {Z : Type*} [TopologicalSpace Z]
    {K : Set Z} {Q L : Z → ℝ} (hk : IsCompact K)
    (hq : ContinuousOn Q K) (hl : ContinuousOn L K)
    (hp : ∀ z ∈ K, L z = 0 → 0 < Q z) :
    ∃ D : ℝ, 0 < D ∧ ∀ z ∈ K, 0 < Q z + D * L z ^ 2 := by
  let S := (fun z => (Q z, L z)) '' K
  let E := S ∩ {p : ℝ × ℝ | p.1 ≤ 0}
  have hs : IsCompact S := hk.image_of_continuousOn (hq.prodMk hl)
  have he : IsCompact E := hs.inter_right (isClosed_le continuous_fst continuous_const)
  have pos : ∀ p ∈ E, 0 < p.2 ^ 2 := by
    rintro _ ⟨⟨z, hz, rfl⟩, hbad⟩
    exact sq_pos_of_ne_zero (fun h => (not_lt_of_ge hbad) (hp z hz h))
  obtain ⟨δ, hδ, hmin⟩ := he.exists_forall_le'
    (f := fun p => p.2 ^ 2) (by fun_prop) pos
  obtain ⟨m, hm⟩ := hk.bddBelow_image hq
  let D := (1 + |m|) / δ
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D, hd, ?_⟩
  intro z hz
  rcases lt_or_ge 0 (Q z) with h | h
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg hd.le (sq_nonneg _))
  have h₁ : δ ≤ L z ^ 2 := hmin (Q z,L z) ⟨⟨z,hz,rfl⟩,h⟩
  have h₂ := mul_le_mul_of_nonneg_left h₁ hd.le
  have h₃ : D * δ = 1 + |m| := div_mul_cancel₀ _ hδ.ne'
  have h₄ : m ≤ Q z := hm (mem_image_of_mem Q hz)
  linarith only [h₂, h₃, h₄, neg_le_abs m]

/-- Lemma 4.8. The error can measure distance of two incoming positions,
the gap is the potential increase and the sum is the length of the total
incoming momentum. No exact meeting is required to exist. -/
theorem uniform_meetings {Z : Type*} [TopologicalSpace Z]
    {K : Set Z} {err gap mom : Z → ℝ} {γ : ℝ}
    (hk : IsCompact K) (hγ : 0 < γ)
    (he : ContinuousOn err K) (hg : ContinuousOn gap K) (hm : ContinuousOn mom K)
    (hn : ∀ z ∈ K, 0 ≤ err z)
    (href : ∀ z ∈ K, err z = 0 → 4*γ ≤ gap z ∧ 0 < mom z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, err z < δ → 3*γ + δ ≤ gap z ∧ δ ≤ mom z := by
  let f (z : Z) := max (err z) (min (gap z - 3*γ) (mom z))
  have hf : ContinuousOn f K := he.sup ((hg.sub (continuousOn_const (c := 3*γ))).inf hm)
  have hp (z : Z) (hz : z ∈ K) : 0 < f z := by
    rcases (hn z hz).eq_or_lt with h | h
    · obtain ⟨h₁,h₂⟩ := href z hz h.symm
      exact lt_of_lt_of_le (lt_min (show 0 < gap z - 3*γ by linarith) h₂) (le_max_right _ _)
    · exact h.trans_le (le_max_left _ _)
  obtain ⟨δ, hδ, hmin⟩ := hk.exists_forall_le' hf hp
  refine ⟨δ, hδ, ?_⟩
  intro z hz h
  have h₀ := hmin z hz
  unfold f at h₀
  have h₁ := le_min_iff.mp ((le_max_iff.mp h₀).resolve_left (not_le.mpr h))
  exact ⟨by linarith only [h₁.1], h₁.2⟩

#print axioms rank_one_improvement
#print axioms uniform_meetings

/-- Actual positive moments, before taking the limit in Appendix A.
The factor K·9^j equals C m² B² for m = 2·3^j and K = 4 C B². -/
theorem moment_logs {X : ℕ → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hX : ∀ j, 0 < X j)
    (hstep : ∀ j, X (j+1) ≤ (K * 9^j * X j)^3) (j : ℕ) :
    Real.log (X j) ≤ 2 * (3 : ℝ)^j *
      (Real.log (X 0) / 2 + 3 * Real.log K / 4 + 3 * Real.log 9 / 8) := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have recBound (i : ℕ) : Real.log (X (i+1)) ≤
      3 * (Real.log (X i) + Real.log K + (i : ℝ) * Real.log 9) := by
    have h := Real.log_le_log (hX _) (hstep i)
    rw [Real.log_pow, Real.log_mul (by positivity) (hX i).ne',
      Real.log_mul hk.ne' (by positivity), Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have h := log_uniform (X := fun i => Real.log (X i))
    (Real.log_nonneg hK) (Real.log_nonneg (show 1 ≤ (9 : ℝ) by norm_num)) recBound j
  change 4 * Real.log (X j) ≤ (3 : ℝ)^j *
    (4 * Real.log (X 0) + 6 * Real.log K + 3 * Real.log 9) at h
  linarith only [h]

open MeasureTheory

/-- Pass from spacetime moment bounds to a pointwise bound. Here μ is
the spacetime measure on a regular compact part of the evolution.
Finite mass and positivity on nonempty open sets are essential for
the superlevel-set argument. The bound is independent of that mass. -/
theorem moment_sup {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
    [OpensMeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {v : Z → ℝ} (hv : Continuous v) (hn : ∀ z, 0 ≤ v z)
    {X : ℕ → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hX : ∀ j, 0 < X j)
    (hi : ∀ j : ℕ, Integrable (fun z => v z ^ (2 * 3^j : ℕ)) μ)
    (hm : ∀ j : ℕ, (∫ z, v z ^ (2 * 3^j : ℕ) ∂μ) ≤ X j)
    (hstep : ∀ j, X (j+1) ≤ (K * 9^j * X j)^3) (z : Z) :
    v z ≤ Real.exp (Real.log (X 0) / 2 + 3 * Real.log K / 4 + 3 * Real.log 9 / 8) := by
  let A := Real.log (X 0) / 2 + 3 * Real.log K / 4 + 3 * Real.log 9 / 8
  change v z ≤ Real.exp A
  by_contra! h
  obtain ⟨s, hs, hsz⟩ := exists_between h
  have hs₀ := (Real.exp_pos A).trans hs
  let U := {x | s < v x}
  have hu : IsOpen U := isOpen_lt continuous_const hv
  have hδ : 0 < μ.real U :=
    ENNReal.toReal_pos (hu.measure_ne_zero μ ⟨z, hsz⟩) (measure_ne_top μ U)
  have hl : A < Real.log s := by simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos A) hs
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt
    (-Real.log (μ.real U) / (2 * (Real.log s - A))) (show (1:ℝ) < 3 by norm_num)
  have hj' := (div_lt_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hl))).mp hj
  let m : ℕ := 2 * 3^j
  have hbound : μ.real U * s^m ≤ X j := by
    calc
      _ = ∫ _ in U, s^m ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in U, v x ^ m ∂μ := by
        exact setIntegral_mono_on (integrable_const _).integrableOn (hi j).integrableOn
          hu.measurableSet (fun x hx => pow_le_pow_left₀ hs₀.le (le_of_lt hx) _)
      _ ≤ ∫ x, v x ^ m ∂μ := setIntegral_le_integral (hi j) (ae_of_all _ fun x => pow_nonneg (hn x) _)
      _ ≤ X j := hm j
  have hlog := Real.log_le_log (mul_pos hδ (pow_pos hs₀ m)) hbound
  rw [Real.log_mul hδ.ne' (pow_pos hs₀ m).ne', Real.log_pow] at hlog
  have hupp : Real.log (X j) ≤ 2 * (3:ℝ)^j * A := moment_logs hK hX hstep j
  dsimp only [m] at hlog
  push_cast at hlog
  linarith only [hlog, hupp, hj']

#print axioms moment_logs
#print axioms moment_sup

end Helmholtz.Geodesics
end
