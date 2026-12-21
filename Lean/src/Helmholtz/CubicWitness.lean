import Helmholtz.MomentVanishing

/-!
Lemma B.1, lines 2860–2861 and 2878–2892. Class C.
For the nonvanishing argument choose the first three slopes symmetric about
zero. On one vertical slice all values in [-1,1] occur in the first band,
while the second cubic lies strictly above the pole interval. Repeated
integration by parts gives a sign there without an asymptotic expansion.
-/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Helmholtz.Concentration.Poles

def weight (T : ℝ) (n : ℕ) (x : ℝ) : ℝ := ((T-x)⁻¹)^(n+1)

def exterior (ρ : ℝ → ℝ) (l : ℕ) (T : ℝ) : ℝ :=
  ∫ x in (-1:ℝ)..1, weight T 0 x * iteratedDeriv l ρ x

/-- Lines 2878–2885, support inherited by every derivative. -/
theorem jets_supported {ρ : ℝ → ℝ} (hs : tsupport ρ ⊆ Ioo (-1) 1) (j : ℕ) :
    tsupport (iteratedDeriv j ρ) ⊆ Ioo (-1) 1 := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hs
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem jets_zero {ρ : ℝ → ℝ} (hs : tsupport ρ ⊆ Ioo (-1) 1) (j : ℕ) {x : ℝ}
    (hx : x ∉ Ioo (-1:ℝ) 1) : iteratedDeriv j ρ x = 0 := by
  by_contra hn
  exact hx (jets_supported hs j
    (subset_closure (show x ∈ Function.support (iteratedDeriv j ρ) from hn)))

theorem weight_derivative {T x : ℝ} (hx : x < T) (n : ℕ) :
    HasDerivAt (weight T n) (((n:ℝ)+1) * weight T (n+1) x) x := by
  have hv : HasDerivAt (fun y : ℝ => T-y) (-1) x := (hasDerivAt_id' x).const_sub T
  have hi : HasDerivAt (fun y : ℝ => (T-y)⁻¹) (((T-x)⁻¹)^2) x := by
    simpa only [Pi.inv_def, neg_neg, one_div, inv_pow] using hv.inv (sub_ne_zero.mpr hx.ne')
  have hp := hi.pow (n+1)
  have he : ((n+1 : ℕ) : ℝ) * ((T-x)⁻¹)^(n+1-1) * ((T-x)⁻¹)^2 =
      ((n:ℝ)+1) * weight T (n+1) x := by
    rw [Nat.add_sub_cancel, mul_assoc, ← pow_add]
    simp only [weight, Nat.cast_add, Nat.cast_one, show n+2 = n+1+1 by omega]
  rw [he] at hp
  exact hp

/-- Line 2890. Integrate one derivative at a time, keeping all endpoint
terms in the formula until their supports have been checked. -/
theorem pole_integral {T : ℝ} (hT : 1 < T) (j : ℕ) {ρ : ℝ → ℝ}
    (hr : ContDiff ℝ j ρ) (hs : tsupport ρ ⊆ Ioo (-1) 1)
    (hp : ∀ x, 0 ≤ ρ x) (hne : ρ ≠ 0) (n : ℕ) :
    (∫ x in (-1:ℝ)..1, weight T n x * iteratedDeriv j ρ x) ≠ 0 := by
  have hu (m : ℕ) : ContinuousOn (weight T m) (Icc (-1) 1) :=
    fun x hx => (weight_derivative (hx.2.trans_lt hT) m).continuousAt.continuousWithinAt
  have hab : (-1:ℝ) < 1 := by norm_num
  induction j generalizing n with
  | zero =>
    rw [iteratedDeriv_zero]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    have hx' : x ∈ Ioo (-1:ℝ) 1 := hs
      (subset_closure (show x ∈ Function.support ρ from hx))
    have hw (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : 0 < weight T n t := by
      have := sub_pos.mpr (ht.2.trans_lt hT)
      unfold weight
      positivity
    exact (intervalIntegral.integral_pos hab ((hu n).mul hr.continuous.continuousOn)
      (fun y hy => mul_nonneg (hw y ⟨hy.1.le, hy.2⟩).le (hp y))
      ⟨x,Ioo_subset_Icc_self hx', mul_pos (hw x (Ioo_subset_Icc_self hx'))
        (lt_of_le_of_ne (hp x) (Ne.symm hx))⟩).ne'
  | succ j ih =>
    have hr' : ContDiff ℝ j ρ := hr.of_le (Nat.cast_le.mpr (Nat.le_succ j))
    have hd : Differentiable ℝ (iteratedDeriv j ρ) :=
      hr.differentiable_iteratedDeriv j (Nat.cast_lt.mpr (Nat.lt_succ_self j))
    have hv (x : ℝ) : HasDerivAt (iteratedDeriv j ρ) (iteratedDeriv (j+1) ρ x) x := by
      rw [iteratedDeriv_succ]
      exact (hd x).hasDerivAt
    have hc : ContinuousOn (fun x => ((n:ℝ)+1)*weight T (n+1) x) [[(-1:ℝ),1]] := by
      rw [uIcc_of_le hab.le]
      exact continuousOn_const.mul (hu _)
    have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (-1:ℝ)) (b := 1) (u := weight T n)
      (u' := fun x => ((n:ℝ)+1) * weight T (n+1) x)
      (v := iteratedDeriv j ρ) (v' := iteratedDeriv (j+1) ρ)
      (fun x hx => weight_derivative (by rw [uIcc_of_le hab.le] at hx; exact hx.2.trans_lt hT) n)
      (fun x _ => hv x) hc.intervalIntegrable
      ((hr.continuous_iteratedDeriv' (j+1)).intervalIntegrable _ _)
    rw [hb, jets_zero hs j (by simp : (1:ℝ) ∉ Ioo (-1) 1),
      jets_zero hs j (by simp : (-1:ℝ) ∉ Ioo (-1) 1), mul_zero, mul_zero,
      sub_zero, zero_sub, neg_ne_zero]
    simp_rw [mul_assoc ((n:ℝ)+1)]
    rw [intervalIntegral.integral_const_mul]
    exact mul_ne_zero (by positivity) (ih hr' (n+1))

/-- The nonzero derivative used in lines 2891–2892 follows from the strictly
signed exterior integral, so no lower bound on any chosen derivative is assumed. -/
theorem interior_jet (l : ℕ) {ρ : ℝ → ℝ} (hr : ContDiff ℝ l ρ)
    (hs : tsupport ρ ⊆ Ioo (-1) 1) (hp : ∀ x, 0 ≤ ρ x) (hne : ρ ≠ 0) :
    ∃ t ∈ Ioo (-1:ℝ) 1, iteratedDeriv l ρ t ≠ 0 := by
  by_contra hn₀
  have hall : ∀ t ∈ Ioo (-1:ℝ) 1, iteratedDeriv l ρ t = 0 := by
    intro t ht
    exact not_ne_iff.mp (fun hn => hn₀ ⟨t,ht,hn⟩)
  have hzero (t : ℝ) : iteratedDeriv l ρ t = 0 := by
    by_cases ht : t ∈ Ioo (-1:ℝ) 1
    · exact hall t ht
    · exact jets_zero hs l ht
  apply pole_integral (T := 2) (by norm_num) l hr hs hp hne 0
  simp [hzero]

def poly (a b d : ℝ) (s : Plane) : ℝ :=
  cubic (s 1+a*s 0) (s 1+b*s 0) (s 1+d*s 0)

def slope (a b d : ℝ) (s : Plane) : ℝ :=
  cubicSlope (s 1+a*s 0) (s 1+b*s 0) (s 1+d*s 0)

def first (c : ℝ) := poly (-c/2) 0 (c/2)
def second (c : ℝ) := poly (c/4) (c/3) (3*c/4)

/-- Line 2860. The two triples can be chosen in a strict order in (-c,c). -/
theorem slopes {c : ℝ} (hc : 0 < c) :
    -c < -c/2 ∧ -c/2 < 0 ∧ (0:ℝ) < c/4 ∧ c/4 < c/3 ∧
      c/3 < c/2 ∧ c/2 < 3*c/4 ∧ 3*c/4 < c := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Lines 2891–2892. A single slice, σ = 24/c, works for every t in the
pole interval. On this slice the second cubic is strictly greater than one. -/
theorem separate {c t : ℝ} (hc : 0 < c) (ht : t ∈ Ioo (-1:ℝ) 1) :
    ∃ s : Plane, first c s = t ∧ 1 < second c s := by
  let f := fun p : ℝ => cubic (p-12) p (p+12)
  have hf : Continuous f := by unfold f cubic; fun_prop
  have ht' : t ∈ Icc (f 1) (f (-1)) := by
    obtain ⟨h₀,h₁⟩ := ht
    constructor <;> norm_num [f, cubic] <;> linarith
  obtain ⟨p,⟨hp,hp'⟩,he⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1)
    hf.continuousOn ht'
  refine ⟨!₂[24/c,p],?_,?_⟩
  · change cubic (p+(-c/2)*(24/c)) (p+0*(24/c)) (p+(c/2)*(24/c)) = t
    rw [show -c/2*(24/c) = -12 by field_simp <;> ring,
        show c/2*(24/c) = 12 by field_simp <;> ring, zero_mul, add_zero]
    exact he
  · change 1 < cubic (p+c/4*(24/c)) (p+c/3*(24/c)) (p+3*c/4*(24/c))
    rw [show c/4*(24/c) = 6 by field_simp <;> ring,
        show c/3*(24/c) = 8 by field_simp <;> ring,
        show 3*c/4*(24/c) = 18 by field_simp <;> ring]
    have hm := mul_le_mul (by linarith : 5 ≤ p+6) (by linarith : 7 ≤ p+8)
      (by norm_num) (by linarith)
    have hb := mul_le_mul hm (by linarith : 17 ≤ p+18) (by norm_num) (by linarith)
    unfold cubic
    linarith

/-- The one-variable boundary value still has to be identified with the
Cauchy limit in the paper. At a critical point outside the band both choices
of sign give zero. Inside the band the slope cannot vanish. -/
def ImaginaryTrace (ρ : ℝ → ℝ) (l : ℕ) (a b d : ℝ) (B : Plane → ℂ) : Prop :=
  ∀ s, (B s).im = (if slope a b d s < 0 then Real.pi else -Real.pi) *
    iteratedDeriv l ρ (poly a b d s)

theorem trace_off_band {ρ : ℝ → ℝ} {l : ℕ} {a b d : ℝ} {B : Plane → ℂ}
    (hs : tsupport ρ ⊆ Ioo (-1) 1) (hb : ImaginaryTrace ρ l a b d B)
    {s : Plane} (h : s ∉ band a b d) : (B s).im = 0 := by
  have ht : poly a b d s ∉ Ioo (-1:ℝ) 1 := by
    intro hu
    exact h (show |poly a b d s| ≤ 1 from abs_le.mpr ⟨hu.1.le, hu.2.le⟩)
  rw [hb s, jets_zero hs l ht, mul_zero]

/-- Lemma B.1, lines 2887–2892. The product is nonzero in imaginary part
and its imaginary support is contained in the stated pair of bands. -/
theorem product_trace {c : ℝ} (hc : 0 < c) {l : ℕ} {ρ : ℝ → ℝ}
    (hr : ContDiff ℝ l ρ) (hs : tsupport ρ ⊆ Ioo (-1) 1)
    (hp : ∀ x, 0 ≤ ρ x) (hne : ρ ≠ 0) {B₁ B₂ : Plane → ℂ}
    (h₁ : ImaginaryTrace ρ l (-c/2) 0 (c/2) B₁)
    (h₂ : ImaginaryTrace ρ l (c/4) (c/3) (3*c/4) B₂)
    (hout : ∀ s, 1 < second c s → (B₂ s).re = exterior ρ l (second c s)) :
    (∃ s, (B₁ s * B₂ s).im ≠ 0) ∧
      (∀ s ∉ band (-c/2) 0 (c/2) ∪ band (c/4) (c/3) (3*c/4),
        (B₁ s * B₂ s).im = 0) := by
  constructor
  · obtain ⟨t,ht,hg⟩ := interior_jet l hr hs hp hne
    obtain ⟨s,he,hb⟩ := separate hc ht
    have hn : s ∉ band (c/4) (c/3) (3*c/4) := by
      intro h
      exact (not_le_of_gt hb)
        ((le_abs_self (second c s)).trans (show |second c s| ≤ 1 from h))
    have hne₁ : (B₁ s).im ≠ 0 := by
      unfold first at he
      rw [h₁ s, he]
      exact mul_ne_zero (by split <;> simp [Real.pi_ne_zero]) hg
    have hne₂ : (B₂ s).re ≠ 0 := by
      rw [hout s hb]
      exact pole_integral hb l hr hs hp hne 0
    refine ⟨s,?_⟩
    rw [Complex.mul_im, trace_off_band hs h₂ hn, mul_zero, zero_add]
    exact mul_ne_zero hne₁ hne₂
  · intro s hn
    rw [Complex.mul_im, trace_off_band hs h₁ (fun h => hn (Or.inl h)),
      trace_off_band hs h₂ (fun h => hn (Or.inr h)), mul_zero, zero_mul, add_zero]

/-- Lines 2878–2888. A concrete smooth bump avoids any nonemptiness assumption. -/
def bump : ContDiffBump (0:ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

/-- Subtraction at a pole in [-1,1] on the larger interval [-2,2].
The elementary logarithm here is the real principal value of 1/(T-x).
Equality to the holomorphic upper boundary limit is a separate target. -/
def principal (l : ℕ) (T : ℝ) : ℝ :=
  if 1 < |T| then exterior bump l T
  else
    (∫ x in (-2:ℝ)..2, (iteratedDeriv l bump x - iteratedDeriv l bump T)/(T-x)) +
      iteratedDeriv l bump T * Real.log ((2+T)/(2-T))

def boundary (l : ℕ) (a b d : ℝ) (s : Plane) : ℂ :=
  ⟨principal l (poly a b d s),
    (if slope a b d s < 0 then Real.pi else -Real.pi) *
      iteratedDeriv l bump (poly a b d s)⟩

def candidate (c : ℝ) (l : ℕ) (s : Plane) : ℂ :=
  boundary l (-c/2) 0 (c/2) s * boundary l (c/4) (c/3) (3*c/4) s

theorem candidate_trace {c : ℝ} (hc : 0 < c) (l : ℕ) :
    (∃ s, (candidate c l s).im ≠ 0) ∧
      (∀ s ∉ band (-c/2) 0 (c/2) ∪ band (c/4) (c/3) (3*c/4),
        (candidate c l s).im = 0) := by
  have hs : tsupport (bump : ℝ → ℝ) ⊆ Ioo (-1) 1 := by
    rw [bump.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    change |t| ≤ 1/2 at ht
    exact abs_lt.mp (ht.trans_lt (by norm_num))
  have hn : (bump : ℝ → ℝ) ≠ 0 := by
    intro h
    have h₀ : bump 0 = 1 := bump.one_of_mem_closedBall
      (Metric.mem_closedBall_self bump.rIn_pos.le)
    exact one_ne_zero (h₀.symm.trans (congrFun h 0))
  have hr : ContDiff ℝ l (bump : ℝ → ℝ) := by
    rw [← WithTop.coe_natCast]
    exact bump.contDiff
  refine product_trace hc hr hs bump.nonneg' hn
    (B₁ := boundary l (-c/2) 0 (c/2)) (B₂ := boundary l (c/4) (c/3) (3*c/4))
    (fun _ => rfl) (fun _ => rfl) ?_
  intro s ht
  change principal l (second c s) = _
  exact if_pos (ht.trans_le (le_abs_self _))

/-- Lemma B.1, lines 2878–2892. This part of the construction needs only
c > 0 and supplies a nonzero function with finite-area closed support. -/
theorem candidate_nonzero_finite {c : ℝ} (hc : 0 < c) (l : ℕ) :
    (fun s => (candidate c l s).im) ≠ 0 ∧
      volume (tsupport (fun s => (candidate c l s).im)) < ⊤ := by
  obtain ⟨⟨s,hs⟩,h⟩ := candidate_trace hc l
  refine ⟨fun he => hs (congrFun he s), ?_⟩
  have hi : tsupport (fun s => (candidate c l s).im) ⊆
      band (-c/2) 0 (c/2) ∪ band (c/4) (c/3) (3*c/4) := by
    apply closure_minimal _ ((band_closed _ _ _).union (band_closed _ _ _))
    intro z hz
    by_contra hn
    exact hz (h z hn)
  apply (measure_mono hi).trans_lt
  exact measure_union_lt_top (band_finite (by linarith) (by linarith) (by linarith))
    (band_finite (by linarith) (by linarith) (by linarith))

/-- Lines 2913–2942. What remains for the explicit candidate is precisely
the smooth cone estimate and inversion of the line slices with decay.
No moment, support-area, nonvanishing or compactness hypothesis is used. -/
theorem finish_slices {q : Plane → ℝ} {c K : ℝ} {r D : ℕ}
    (hc : 0 < c) (hr : 6 ≤ r) (hq : ContDiff ℝ r q)
    (hs : tsupport q ⊆ {z : Plane | |z 0| ≤ c}) (hK : 0 ≤ K)
    (hdec : ∀ x y : ℝ, |q !₂[x,y]| * (1 + |y|)^2 ≤ K)
    (hline : ∀ s : Plane, lineIntegral q s = (candidate c (2*D) s).im)
    (hhalf : ∀ ξ ∈ tsupport (hat (candidate c (2*D))), ∀ v : ℝ, |v| < 1/c →
      0 ≤ v * ξ 0 + ξ 1)
    (hG : ContDiff ℝ D (candidate c (2*D)))
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ D, ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (candidate c (2*D)) z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹) :
    AreaWitness c r D q (candidate c (2*D)) := by
  obtain ⟨hn,hv⟩ := candidate_trace hc (2*D)
  exact Moments.area_from_decay hc hr hq hs hK hdec hline hn
    (a₁ := -c/2) (b₁ := 0) (c₁ := c/2) (a₂ := c/4) (b₂ := c/3) (c₂ := 3*c/4)
    ⟨by linarith,by linarith,by linarith⟩ ⟨by linarith,by linarith,by linarith⟩
    hv hhalf hG hg

#print axioms jets_supported
#print axioms jets_zero
#print axioms weight_derivative
#print axioms pole_integral
#print axioms interior_jet
#print axioms slopes
#print axioms separate
#print axioms trace_off_band
#print axioms product_trace
#print axioms candidate_trace
#print axioms candidate_nonzero_finite
#print axioms finish_slices
end Helmholtz.Concentration.Poles
end
