import Helmholtz.HolomorphicPencil

/-! Appendix B.1, lines 2906–2909, class C.
Only quadratic decay along each fixed complex line is needed. No common
constant up to the two limiting directions is claimed. -/
noncomputable section
open MeasureTheory Set Filter Complex Metric
open scoped Topology Interval
namespace Helmholtz.Concentration.Lines

/-- Simultaneous lower bound on the complex denominator for all poles. -/
theorem far_pole {u v w : ℂ} {s t : ℝ} (hs : 4 ≤ s)
    (hu : s ≤ ‖u‖) (hv : s ≤ ‖v‖) (hw : s ≤ ‖w‖)
    (ht : |t| ≤ 1) : s^2 ≤ ‖triple u v w - (t:ℂ)‖ := by
  have hu' := hs.trans hu
  have hv' := hs.trans hv
  have hw' := hs.trans hw
  have H (a b d : ℝ) (ha : 4 ≤ a) (hb : 4 ≤ b) (hd : 4 ≤ d) :
      16*a ≤ a*b*d := by
    have h := mul_le_mul hb hd (by norm_num) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ a)]
  have h₁ := H _ _ _ hu' hv' hw'
  have h₂ := H _ _ _ hv' hu' hw'
  have h₃ := H _ _ _ hw' hu' hv'
  have h₄ : 4*s^2 ≤ ‖u‖*‖v‖*‖w‖ := by
    have h := mul_le_mul hu hv (by linarith) (norm_nonneg _)
    nlinarith only [mul_le_mul h hw' (by norm_num) (by positivity)]
  let e := triple u v w - (t:ℂ)
  have h₅ : ‖u‖*‖v‖*‖w‖ ≤ ‖e‖+‖u‖+‖v‖+‖w‖+|t| := by
    have he : u*v*w = e+u+v+w+(t:ℂ) := by unfold e triple; ring
    rw [← norm_mul, ← norm_mul, he]
    have h₇ := norm_add_le (e+u+v+w) (t:ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h₇
    linarith only [norm_add_le e u, norm_add_le (e+u) v, norm_add_le (e+u+v) w, h₇]
  change s^2 ≤ ‖e‖
  nlinarith only [h₁,h₂,h₃,h₄,h₅,hu',ht]

def margin (c v : ℝ) := (1-c*|v|)/2

theorem margin_pos {c v : ℝ} (hc : 0 < c) (hv : |v| < 1/c) : 0 < margin c v := by
  unfold margin
  nlinarith [(lt_div_iff₀ hc).mp hv]

theorem large_shift {x v c d : ℝ} {z : ℂ} (hd : |d| < c)
    (h : c*|x| ≤ margin c v * ‖z‖) :
    margin c v * ‖z‖ ≤ ‖shifted x v d z‖ := by
  have h₀ := norm_add_le ((x:ℂ)) ((v:ℂ)*z)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at h₀
  have h₁ : ‖z‖ ≤ ‖shifted x v d z‖ + |d| * ‖(x:ℂ)+(v:ℂ)*z‖ := by
    have hn := norm_sub_le (shifted x v d z) ((d:ℂ)*((x:ℂ)+(v:ℂ)*z))
    rw [show shifted x v d z - (d:ℂ)*((x:ℂ)+(v:ℂ)*z) = z by unfold shifted; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
    exact hn
  have h₂ := mul_le_mul hd.le h₀ (norm_nonneg _) ((abs_nonneg d).trans hd.le)
  unfold margin at *
  nlinarith only [h,h₁,h₂]

theorem branch_far {x v c a b d M : ℝ} {z : ℂ} {l : ℕ}
    (ha : |a| < c) (hb : |b| < c) (hd : |d| < c)
    (hg : ∀ t ∈ Icc (-1:ℝ) 1, ‖jet l t‖ ≤ M)
    (h₀ : c*|x| ≤ margin c v * ‖z‖) (h₁ : 4 ≤ margin c v * ‖z‖) :
    ‖branch l x v a b d z‖ * (margin c v * ‖z‖)^2 ≤ 2*M := by
  let s := margin c v * ‖z‖
  have hs : 0 < s := lt_of_lt_of_le (by norm_num : (0:ℝ)<4) h₁
  have hm : 0 ≤ M := (norm_nonneg _).trans (hg 0 (by norm_num))
  have hi : ‖branch l x v a b d z‖ ≤ M/s^2 * |(1:ℝ) - -1| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    have ht' : t ∈ Icc (-1:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hp : s^2 ≤ ‖polynomialLine x v a b d z - (t:ℂ)‖ :=
      far_pole h₁ (large_shift ha h₀) (large_shift hb h₀) (large_shift hd h₀)
        (abs_le.mpr ht')
    rw [norm_mul, norm_inv, Complex.norm_real, ← div_eq_mul_inv]
    exact div_le_div₀ hm (hg t ht') (by positivity) hp
  rw [show |(1:ℝ) - -1| = 2 by norm_num, div_mul_eq_mul_div] at hi
  change ‖branch l x v a b d z‖ * s^2 ≤ _
  exact ((le_div_iff₀ (by positivity : 0 < s^2)).mp hi).trans_eq (mul_comm _ _)

theorem far_extension {x v c M : ℝ} {z : ℂ} {l : ℕ}
    (hc : 0 < c) (hv : |v| < 1/c) (hz : 0 < z.im)
    (hg : ∀ t ∈ Icc (-1:ℝ) 1, ‖jet l t‖ ≤ M)
    (hR : 1 ≤ ‖z‖) (h₀ : c*|x| ≤ margin c v * ‖z‖)
    (h₁ : 4 ≤ margin c v * ‖z‖) :
    ‖extension c l x v z‖ * (1+‖z‖^2) ≤ 8*M^2/(margin c v)^2 := by
  have hm := margin_pos hc hv
  have hu := branch_far (a := -c/2) (b := 0) (d := c/2)
    (by rw [abs_lt]; constructor <;> linarith) (by rwa [abs_zero])
    (by rw [abs_lt]; constructor <;> linarith) hg h₀ h₁
  have hw := branch_far (a := c/4) (b := c/3) (d := 3*c/4)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) hg h₀ h₁
  have hw' : ‖branch l x v (c/4) (c/3) (3*c/4) z‖ ≤ 2*M := by
    refine le_trans ?_ hw
    exact le_mul_of_one_le_right (norm_nonneg _) (by nlinarith [h₁])
  rw [extension, if_pos hz, norm_mul, le_div_iff₀ (by positivity)]
  have hM := (norm_nonneg _).trans (hg 0 (by norm_num))
  have hp := mul_le_mul hu hw' (norm_nonneg _) (by positivity)
  have hb : 1+‖z‖^2 ≤ 2*‖z‖^2 := by nlinarith
  calc
    _ ≤ ‖branch l x v (-c/2) 0 (c/2) z‖ * ‖branch l x v (c/4) (c/3) (3*c/4) z‖ *
        (2*‖z‖^2) * margin c v ^2 := by gcongr
    _ = 2 * ((‖branch l x v (-c/2) 0 (c/2) z‖ * (margin c v * ‖z‖)^2) *
        ‖branch l x v (c/4) (c/3) (3*c/4) z‖) := by ring
    _ ≤ 2*(2*M*(2*M)) := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = _ := by ring

/-- The compact half disc, the large complex points and the real boundary
can be controlled by one constant once the direction and intercept are fixed. -/
theorem extension_decay {x v c : ℝ} {l : ℕ} (hc : 0 < c) (hv : |v| < 1/c)
    (he : ContinuousOn (extension c l x v) upper)
    {C : ℝ} (hb : ∀ t : ℝ, ‖Poles.candidate c l (shear v (x,t))‖ * (1+|t|^2) ≤ C) :
    ∃ K : ℝ, ∀ z ∈ upper, ‖extension c l x v z‖ * (1+‖z‖^2) ≤ K := by
  have hm := margin_pos hc hv
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).exists_bound_of_continuousOn
    (jet_continuous l).continuousOn
  let R := max 1 (max (c*|x|/margin c v) (4/margin c v))
  have hcl : IsClosed upper := isClosed_le continuous_const Complex.continuous_im
  let S := closedBall (0:ℂ) R ∩ upper
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right hcl
  have hh : ContinuousOn (fun z : ℂ => ‖extension c l x v z‖ * (1+‖z‖^2)) S :=
    (he.mono inter_subset_right).norm.mul (by fun_prop)
  obtain ⟨U,hU⟩ := hs.exists_bound_of_continuousOn hh
  refine ⟨max U (max C (8*M^2/(margin c v)^2)), ?_⟩
  intro z hz
  by_cases hr : ‖z‖ ≤ R
  · have ht := hU z ⟨by rwa [Metric.mem_closedBall,dist_zero_right],hz⟩
    rw [Real.norm_eq_abs] at ht
    exact ((le_abs_self _).trans ht).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rcases eq_or_lt_of_le (show 0 ≤ z.im from hz) with h | h
  · apply le_trans _ (le_max_left _ _)
    have heq : z = (z.re:ℂ) := by apply Complex.ext <;> simp [← h]
    conv_lhs => rw [heq, extension_real,Complex.norm_real,Real.norm_eq_abs]
    exact hb _
  · have hlarge := (not_le.mp hr).le
    have hclip : max (c*|x|/margin c v) (4/margin c v) ≤ ‖z‖ :=
      (le_max_right _ _).trans hlarge
    have h₀ : c*|x| ≤ margin c v*‖z‖ := by
      rw [mul_comm (margin c v)]
      exact (div_le_iff₀ hm).mp ((le_max_left _ _).trans hclip)
    have h₁ : 4 ≤ margin c v*‖z‖ := by
      rw [mul_comm]
      exact (div_le_iff₀ hm).mp ((le_max_right _ _).trans hclip)
    exact (far_extension hc hv h hM ((le_max_left _ _).trans hlarge) h₀ h₁).trans
      (le_max_right _ _)

theorem real_decay {G : Plane → ℂ} {C : ℝ} {D : ℕ} (hd : 2 ≤ D)
    (hC : 0 ≤ C) (hg : ∀ z : Plane, ‖G z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹)
    (v x t : ℝ) : ‖G (shear v (x,t))‖ * (1+|t|^2) ≤ C := by
  have h₁ : 1+|t|^2 ≤ (1+|v*t+x|+|t|)^D := by
    apply le_trans _ (pow_le_pow_right₀ _ hd)
    · nlinarith [abs_nonneg (v*t+x), abs_nonneg t,
        mul_nonneg (abs_nonneg (v*t+x)) (abs_nonneg t)]
    · linarith [abs_nonneg (v*t+x), abs_nonneg t]
  have h₂ := hg (shear v (x,t))
  rw [← div_eq_mul_inv] at h₂
  have h₃ : ‖G (shear v (x,t))‖ ≤ C/(1+|t|^2) :=
    h₂.trans (div_le_div₀ hC le_rfl (by positivity) h₁)
  exact (le_div_iff₀ (by positivity)).mp h₃

/-- B.1. Real-axis continuity and the real estimates remain open. -/
theorem candidate_from_boundary {c K : ℝ} {r D : ℕ}
    (hc : 0 < c) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D)
    (hG : ContDiff ℝ D (Poles.candidate c (2*D)))
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ D, ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (Poles.candidate c (2*D)) z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹)
    (hb : ∀ v : ℝ, |v| < 1/c → ∀ x : ℝ, ContinuousOn (extension c (2*D) x v) upper)
    (hh : Integrable (hat (imagPart (Poles.candidate c (2*D)))) volume)
    (hq : ContDiff ℝ r (reconstructed (imagPart (Poles.candidate c (2*D)))))
    (hK : 0 ≤ K)
    (hdec : ∀ x y : ℝ, |reconstructed (imagPart (Poles.candidate c (2*D))) !₂[x,y]| *
      (1 + |y|)^2 ≤ K) :
    AreaWitness c r D (reconstructed (imagPart (Poles.candidate c (2*D))))
      (Poles.candidate c (2*D)) := by
  refine candidate_contour hc hr hD hG hg ?_ hh hq hK hdec
  intro v hv x
  obtain ⟨C,hC,h⟩ := hg
  have h₀ (z : Plane) : ‖Poles.candidate c (2*D) z‖ ≤ C * ((1+|z 0|+|z 1|)^D)⁻¹ := by
    simpa only [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le D) z
  obtain ⟨A,hd⟩ := extension_decay hc hv (hb v hv x)
    (real_decay (by omega) hC.le h₀ v x)
  exact ⟨extension c (2*D) x v, A, hb v hv x,
    extension_holomorphic hc hv _ _, extension_real _ _ _ _, hd⟩

#print axioms far_pole
#print axioms margin_pos
#print axioms large_shift
#print axioms branch_far
#print axioms far_extension
#print axioms extension_decay
#print axioms real_decay
#print axioms candidate_from_boundary
end Helmholtz.Concentration.Lines
end
