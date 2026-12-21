import PoleBounds

/- Appendix B.1, lines 2893–2903. A quantitative replacement for the
compactness argument about the two leading homogeneous cubics.
This draft is outside the compiled module count. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace Helmholtz.Concentration.Lines

def loss (c : ℝ) := 1+(1+c)*(12/c)

def sizeAt (z : Plane) : ℝ := 1+|z 0|+|z 1|

theorem loss_ge_one {c : ℝ} (hc : 0 < c) : 1 ≤ loss c :=
  le_add_of_nonneg_right (by positivity)

theorem cross_large {c a b u p s : ℝ} (hc : 0 < c) (ha : |a| ≤ c)
    (hab : c/6 ≤ |a-b|) (hs : 4 ≤ s) (hR : 1+|u|+|p| = 2*loss c*s)
    (hsmall : |p+a*u| < s) : s ≤ |p+b*u| := by
  by_contra! hb
  have h₁ : c/6*|u| ≤ |(p+a*u)-(p+b*u)| := by
    rw [show p+a*u-(p+b*u) = (a-b)*u by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right hab (abs_nonneg u)
  have hu : |u| < 12/c*s := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hc]
    have hsub := abs_add_le (p+a*u) (-(p+b*u))
    rw [← sub_eq_add_neg,abs_neg] at hsub
    linarith
  have hp : |p| < s + c*|u| := by
    have h := abs_add_le (p+a*u) (-(a*u))
    rw [← sub_eq_add_neg,abs_neg,add_sub_cancel_right,abs_mul] at h
    linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg u)]
  have hR' : 1+|u|+|p| < 1 + loss c*s := by
    unfold loss
    linarith [mul_lt_mul_of_pos_left hu (by linarith : 0 < 1+c)]
  have hbig : 4 ≤ loss c*s :=
    le_trans hs (le_mul_of_one_le_left (by linarith) (loss_ge_one hc))
  linarith

theorem cubic_lower {u v w s : ℝ} (hs : 4 ≤ s) (hu : s ≤ |u|)
    (hv : s ≤ |v|) (hw : s ≤ |w|) : s^3 ≤ 2*|cubic u v w| := by
  have h₀ : 0 ≤ s := by linarith
  have h₁ : s^3 ≤ |u| * |v| * |w| := by
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul hu hv h₀ (abs_nonneg _)) hw h₀ (by positivity)
  have h₂ (a b d : ℝ) (ha : s ≤ |a|) (hb : s ≤ |b|) (hd : s ≤ |d|) :
      16*|a| ≤ |a| * |b| * |d| := by
    have hbd : 16 ≤ |b| * |d| := by
      have h := mul_le_mul (hs.trans hb) (hs.trans hd) (by norm_num) (abs_nonneg _)
      norm_num at h
      exact h
    linarith only [mul_le_mul_of_nonneg_right hbd (abs_nonneg a)]
  have h₃ : |u| * |v| * |w| ≤ |cubic u v w|+|u|+|v|+|w| := by
    have he : u*v*w = cubic u v w+u+v+w := by unfold cubic; ring
    rw [← abs_mul,← abs_mul,he]
    linarith only [abs_add_le (cubic u v w) u, abs_add_le (cubic u v w+u) v,
      abs_add_le (cubic u v w+u+v) w]
  linarith only [h₁,h₂ u v w hu hv hw,h₂ v u w hv hu hw,h₂ w u v hw hu hv,
    h₃,abs_nonneg (cubic u v w)]

theorem one_large_cubic {c : ℝ} (hc : 0 < c) (z : Plane) {s : ℝ}
    (hs : 4 ≤ s) (he : sizeAt z = 2*loss c*s) :
    s^3 ≤ 2*|Poles.first c z| ∨ s^3 ≤ 2*|Poles.second c z| := by
  let f (a : ℝ) := z 1 + a*z 0
  by_cases hall : s ≤ |f (-c/2)| ∧ s ≤ |f 0| ∧ s ≤ |f (c/2)|
  · exact Or.inl (cubic_lower hs hall.1 hall.2.1 hall.2.2)
  right
  have ha : ∃ a : ℝ, (a = -c/2 ∨ a = 0 ∨ a = c/2) ∧ |f a| < s := by
    by_cases h₁ : s ≤ |f (-c/2)|
    · by_cases h₂ : s ≤ |f 0|
      · exact ⟨c/2,Or.inr (Or.inr rfl),lt_of_not_ge (fun h₃ => hall ⟨h₁,h₂,h₃⟩)⟩
      · exact ⟨0,Or.inr (Or.inl rfl),lt_of_not_ge h₂⟩
    · exact ⟨-c/2,Or.inl rfl,lt_of_not_ge h₁⟩
  obtain ⟨a,hchoices,hsmall⟩ := ha
  have hbound : |a| ≤ c := by
    rcases hchoices with rfl | rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  have hlarge (b : ℝ) (hb : b = c/4 ∨ b = c/3 ∨ b = 3*c/4) : s ≤ |f b| := by
    have hsep : c/6 ≤ |a-b| := by
      have hp := le_abs_self (a-b)
      have hm := neg_le_abs (a-b)
      rcases hchoices with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> linarith
    exact cross_large hc hbound hsep hs he hsmall
  exact cubic_lower hs (hlarge _ (Or.inl rfl))
    (hlarge _ (Or.inr (Or.inl rfl))) (hlarge _ (Or.inr (Or.inr rfl)))

theorem global_product_lower {c : ℝ} (hc : 0 < c) (z : Plane) :
    sizeAt z ^ 3 ≤ (8*loss c)^3 *
      ((1+|Poles.first c z|)*(1+|Poles.second c z|)) := by
  have ha : 0 < loss c := lt_of_lt_of_le zero_lt_one (loss_ge_one hc)
  have hz : 0 < sizeAt z := by unfold sizeAt; positivity
  have h₁ : 1 ≤ 1+|Poles.first c z| := le_add_of_nonneg_right (abs_nonneg _)
  have h₂ : 1 ≤ 1+|Poles.second c z| := le_add_of_nonneg_right (abs_nonneg _)
  let P := (1+|Poles.first c z|)*(1+|Poles.second c z|)
  have hp : 1 ≤ P := one_le_mul_of_one_le_of_one_le h₁ h₂
  by_cases h : sizeAt z ≤ 8*loss c
  · exact (pow_le_pow_left₀ hz.le h 3).trans (le_mul_of_one_le_right (by positivity) hp)
  let s := sizeAt z/(2*loss c)
  have hs : 4 ≤ s := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have he : sizeAt z = 2*loss c*s := by unfold s; field_simp
  have hq : s^3 ≤ 2*P := by
    rcases one_large_cubic hc z hs he with hl | hr
    · have h₃ : 1+|Poles.first c z| ≤ P := le_mul_of_one_le_right (by positivity) h₂
      linarith
    · have h₃ : 1+|Poles.second c z| ≤ P := le_mul_of_one_le_left (by positivity) h₁
      linarith
  calc
    sizeAt z ^ 3 = (2*loss c)^3 * s^3 := by rw [he,mul_pow]
    _ ≤ (2*loss c)^3 * (2*P) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ (8*loss c)^3 * P := by
      linarith only [mul_nonneg (pow_nonneg ha.le 3) (zero_le_one.trans hp)]

theorem boundary_weight (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b d : ℝ) (z : Plane),
      ‖Poles.boundary l a b d z‖ * (1+|Poles.poly a b d z|)^(l+1) ≤ C := by
  obtain ⟨A,hA,ha⟩ := principal_weighted l 0
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).exists_bound_of_continuousOn
    (jet_continuous l).continuousOn
  refine ⟨A+Real.pi*|B| * 2^(l+1),by positivity,?_⟩
  intro a b d z
  let T := Poles.poly a b d z
  let w := Poles.boundary l a b d z
  have hr : |w.re| * (1+|T|)^(l+1) ≤ A := by
    change |Poles.principal l T| * (1+|T|)^(l+1) ≤ A
    simpa only [Nat.add_zero,iteratedDeriv_zero] using ha T
  have hi : |w.im| * (1+|T|)^(l+1) ≤ Real.pi*|B| * 2^(l+1) := by
    change |(if Poles.slope a b d z < 0 then Real.pi else -Real.pi)*jet l T| * _ ≤ _
    rw [abs_mul]
    have hπ : |if Poles.slope a b d z < 0 then Real.pi else -Real.pi| = Real.pi := by
      split <;> simp [Real.pi_pos.le]
    rw [hπ]
    by_cases h : T ∈ Ioo (-1:ℝ) 1
    · have hj : |jet l T| ≤ |B| := by
        have he := hB T (Ioo_subset_Icc_self h)
        rw [Real.norm_eq_abs] at he
        exact he.trans (le_abs_self B)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hj Real.pi_pos.le)
        (pow_le_pow_left₀ (by positivity) (by linarith [abs_lt.mpr h]) _)
        (by positivity) (by positivity)
    · have hj : jet l T = 0 := Poles.jets_zero bump_support l h
      rw [hj,abs_zero,mul_zero,zero_mul]
      positivity
  have hn := mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im w)
    (by positivity : 0 ≤ (1+|T|)^(l+1))
  rw [add_mul] at hn
  exact hn.trans (add_le_add hr hi)

/-- Full two-dimensional value bound with the exponent in (coneG) before
any spatial derivatives are taken. All constants precede z. -/
theorem candidate_value {c : ℝ} (hc : 0 < c) (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Plane,
      ‖Poles.candidate c l z‖ * sizeAt z ^ (3*(l+1)) ≤ C := by
  have ha : 0 < loss c := lt_of_lt_of_le zero_lt_one (loss_ge_one hc)
  obtain ⟨B,hB,h⟩ := boundary_weight l
  refine ⟨(B*B)*((8*loss c)^3)^(l+1),by positivity,?_⟩
  intro z
  let u := Poles.boundary l (-c/2) 0 (c/2) z
  let v := Poles.boundary l (c/4) (c/3) (3*c/4) z
  let P := 1+|Poles.first c z|
  let Q := 1+|Poles.second c z|
  let D := (8*loss c)^3
  have hu : ‖u‖ * P^(l+1) ≤ B := h (-c/2) 0 (c/2) z
  have hv : ‖v‖ * Q^(l+1) ≤ B := h (c/4) (c/3) (3*c/4) z
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hz : 0 ≤ sizeAt z := by unfold sizeAt; positivity
  change ‖u*v‖ * sizeAt z ^ (3*(l+1)) ≤ B*B*D^(l+1)
  rw [norm_mul,pow_mul]
  calc
    _ ≤ ‖u‖*‖v‖ * (D*(P*Q))^(l+1) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (global_product_lower hc z) _) (by positivity)
    _ = (‖u‖*P^(l+1)) * (‖v‖*Q^(l+1)) * D^(l+1) := by
      rw [mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hu hv (by positivity) hB.le) (by positivity)

theorem candidate_value_order {c : ℝ} (hc : 0 < c) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Plane,
      ‖Poles.candidate c (2*D) z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹ := by
  obtain ⟨C,hC,h⟩ := candidate_value hc (2*D)
  refine ⟨C,hC,?_⟩
  intro z
  have hz : 1 ≤ sizeAt z := by unfold sizeAt; linarith [abs_nonneg (z 0),abs_nonneg (z 1)]
  have hz' : 0 < sizeAt z := zero_lt_one.trans_le hz
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hz' D)).mpr
    ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hz (by omega : D ≤ 3*(2*D+1))) (norm_nonneg _)).trans (h z))

theorem candidate_integrable {c : ℝ} (hc : 0 < c) {D : ℕ} (hd : 4 ≤ D) :
    Integrable (Poles.candidate c (2*D)) volume := by
  obtain ⟨C,hC,h⟩ := candidate_value_order hc D
  exact integrable_of_decay hd (candidate_smooth c (2*D)).continuous hC.le h

/-- Combine the proved zeroth order with the still open positive-order
bounds, retaining the same weight and using one uniform constant. -/
theorem all_orders_of_positive {c : ℝ} (hc : 0 < c) (D : ℕ)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 1 ≤ i → i ≤ D → ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (Poles.candidate c (2*D)) z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ≤ D, ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (Poles.candidate c (2*D)) z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹ := by
  obtain ⟨B,hB,h⟩ := candidate_value_order hc D
  obtain ⟨C,hC,hc'⟩ := hg
  refine ⟨max B C,hB.trans_le (le_max_left _ _),?_⟩
  intro i hi z
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [norm_iteratedFDeriv_zero]
    exact (h z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hc' i hpos hi z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem candidate_after_value {c K : ℝ} {r D : ℕ}
    (hc : 0 < c) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 1 ≤ i → i ≤ D → ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (Poles.candidate c (2*D)) z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹)
    (hh : Integrable (hat (imagPart (Poles.candidate c (2*D)))) volume)
    (hq : ContDiff ℝ r (reconstructed (imagPart (Poles.candidate c (2*D)))))
    (hK : 0 ≤ K)
    (hdec : ∀ x y : ℝ, |reconstructed (imagPart (Poles.candidate c (2*D))) !₂[x,y]| *
      (1 + |y|)^2 ≤ K) :
    AreaWitness c r D (reconstructed (imagPart (Poles.candidate c (2*D))))
      (Poles.candidate c (2*D)) := by
  exact candidate_after_smooth hc hr hD (all_orders_of_positive hc D hg) hh hq hK hdec

#print axioms loss_ge_one
#print axioms cross_large
#print axioms cubic_lower
#print axioms one_large_cubic
#print axioms global_product_lower
#print axioms boundary_weight
#print axioms candidate_value
#print axioms candidate_value_order
#print axioms candidate_integrable
#print axioms all_orders_of_positive
#print axioms candidate_after_value
end Helmholtz.Concentration.Lines
end
