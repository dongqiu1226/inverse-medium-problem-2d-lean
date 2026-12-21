import VirialEscape

/- The coefficient is the same linearMetric used by the distance
comparison. The energy surface and escape time do not change when
we switch the sign of a. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

def medium (f : Plane → ℝ) (a : ℝ) (x : Plane) := 1 + a * f x

theorem medium_eq (f : Plane → ℝ) (a : ℝ) :
    medium f a = fun x => metricValue (linearMetric f) 1 x a := by
  funext x
  exact (linearMetric_eval f a x).symm

theorem medium_derivative {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (a : ℝ) (x : Plane) :
    fderiv ℝ (medium f a) x = a • fderiv ℝ f x := by
  exact ((((hf.differentiable one_ne_zero) x).hasFDerivAt.const_mul a).const_add 1).fderiv

theorem medium_virial {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ K)
    {a : ℝ} (ha : ∀ x, |a| * |f x| ≤ 1/2)
    (hb : ∀ x, |a| * ‖fderiv ℝ f x‖ ≤ 1) (x : Plane) :
    1/2 ≤ medium f a x ∧ medium f a x ≤ 2 ∧
    ‖fderiv ℝ (medium f a) x‖ * ‖x‖ ≤ medium f a x := by
  have hu := ha x
  rw [← abs_mul] at hu
  have hm : 1/2 ≤ medium f a x := by unfold medium; linarith [(abs_le.mp hu).1]
  refine ⟨hm,by unfold medium; linarith [(abs_le.mp hu).2],?_⟩
  rw [medium_derivative hf,norm_smul,Real.norm_eq_abs]
  by_cases hx : x ∈ K
  · change x ∈ closedBall (0 : Plane) (1/3) at hx
    rw [mem_closedBall,dist_zero_right] at hx
    have h := mul_le_mul (hb x) hx (norm_nonneg x) zero_le_one
    linarith
  · have he := zero_derivative_off_support (show x ∉ tsupport f from fun h => hx (hs h)) 1
    have hn := congrArg norm he
    rw [norm_iteratedFDeriv_one,norm_zero] at hn
    rw [hn,mul_zero,zero_mul]
    linarith

theorem small_escape {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ K)
    {a : ℝ} (ha : ∀ x, |a| * |f x| ≤ 1/2)
    (hb : ∀ x, |a| * ‖fderiv ℝ f x‖ ≤ 1) {X P : ℝ → Plane} {R s t : ℝ}
    (h : solves (medium f a) X P) (hE : energy (medium f a) X P s = 1)
    (hx : ‖X s‖ ≤ R) (ht : 4*R < |t-s|) : R < ‖X t‖ := by
  have hd : Differentiable ℝ (medium f a) := by
    have := hf.differentiable one_ne_zero
    unfold medium
    fun_prop
  have hv := medium_virial hf hs ha hb
  exact no_return hd (fun x => lt_of_lt_of_le (by norm_num) (hv x).1)
    (fun x => (hv x).2.1) (fun x => (hv x).2.2) h hE hx ht

/-- Both the scale N and the sign of the amplitude are inside the
common quantifiers. A constant can be selected before N. -/
theorem profile_escape {c : ℝ} {r D : ℕ} {q : Plane → ℝ} {G : Plane → ℂ}
    (hc : 0 < c) (hc' : c < 1/32) (hr : 1 ≤ r) (hw : AreaWitness c r D q G) :
    ∃ A N₀ : ℝ, 0 < A ∧ 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ a : ℝ, |a| * N ≤ A →
      let m := medium (profile q N 1) a
      (∀ x, 1/2 ≤ m x ∧ m x ≤ 2) ∧
      ∀ X P : ℝ → Plane, solves m X P → ∀ R s t : ℝ, energy m X P s = 1 →
        ‖X s‖ ≤ R → 4*R < |t-s| → R < ‖X t‖ := by
  obtain ⟨J,hJ,h⟩ := profile_c1 hr hw.2.1 hw.2.2.1
  obtain ⟨U,hU,hs⟩ := profile_in_disk hc hc' hw
  refine ⟨(1/2)/J,U,by positivity,hU,?_⟩
  intro N hn a ha
  obtain ⟨hf,hf₀,hf₁⟩ := h N (hU.trans hn)
  have h₁ := (le_div_iff₀ hJ).mp ha
  have h₂ : |a| * J ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg a) (hU.trans hn)) hJ.le).trans h₁
  have hq (x : Plane) : |a| * |profile q N 1 x| ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (hf₀ x) (abs_nonneg _)).trans h₂
  have hd (x : Plane) : |a| * ‖fderiv ℝ (profile q N 1) x‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hf₁ x) (abs_nonneg _)).trans (by linarith)
  have hv := medium_virial hf (hs N hn) hq hd
  exact ⟨fun x => ⟨(hv x).1,(hv x).2.1⟩,
    fun _ _ ho _ _ _ he hx ht => small_escape hf (hs N hn) hq hd ho he hx ht⟩

#print axioms medium_eq
#print axioms medium_derivative
#print axioms medium_virial
#print axioms small_escape
#print axioms profile_escape
end Helmholtz.Concentration.Virial
end
