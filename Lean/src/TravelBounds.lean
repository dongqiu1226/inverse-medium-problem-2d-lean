import TravelJet

/-!
Appendix B.2, lines 2953–2989. Classification C.
All comparisons here hold on the original closed disk. The neighborhood
of u=0 may depend on the fixed coefficient jet. No uniform estimate at
u=1 is inferred from this local argument.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def finite_metric (μ : MetricJet) (J : ℕ) := ∀ j ≤ J, ContinuousOn (μ j) K

theorem finite_metric.evaluate {μ : MetricJet} {J : ℕ} (hc : finite_metric μ J)
    (u : ℝ) : ContinuousOn (fun x => metricValue μ J x u) K := by
  induction J with
  | zero =>
    simpa [metricValue] using hc 0 le_rfl
  | succ J ih =>
    have hp := ih (fun j hj => hc j (Nat.le_succ_of_le hj))
    have ht : ContinuousOn (fun x => u^(J+1) * μ (J+1) x) K :=
      continuousOn_const.mul (hc _ le_rfl)
    simp only [metricValue,Finset.sum_range_succ] at hp ⊢
    exact hp.add ht

/-- The Taylor remainder is bounded simultaneously over the whole disk.
The proof successively adds the actual coefficients of metricValue. -/
theorem metric_error {μ : MetricJet} {J : ℕ} (hJ : 1 ≤ J) (hc : finite_metric μ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ 1 → ∀ x ∈ K,
      |metricValue μ J x u - (μ 0 x + u * μ 1 x)| ≤ C*u^2 := by
  induction J with
  | zero => omega
  | succ J ih =>
    cases J with
    | zero =>
      refine ⟨0,le_rfl,?_⟩
      intro u _ x _
      simp [metricValue,Finset.sum_range_succ]
    | succ k =>
      obtain ⟨C,hC,h⟩ := ih (by omega) (fun j hj => hc j (Nat.le_succ_of_le hj))
      have hK : IsCompact K := isCompact_closedBall _ _
      obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hc _ le_rfl)
      refine ⟨C + |B|,by positivity,?_⟩
      intro u hu x hx
      have hμ : |μ (k+2) x| ≤ |B| :=
        (show |μ (k+2) x| ≤ B by simpa [Real.norm_eq_abs] using hB x hx).trans (le_abs_self _)
      have hp : |u|^(k+2) ≤ u^2 := by
        rw [pow_add,sq_abs]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)
      have he : metricValue μ (k+2) x u - (μ 0 x + u * μ 1 x) =
          (metricValue μ (k+1) x u - (μ 0 x + u * μ 1 x)) + u^(k+2)*μ (k+2) x := by
        unfold metricValue
        rw [Finset.sum_range_succ _ (k+2)]
        ring
      rw [he,add_mul]
      refine (abs_add_le _ _).trans (add_le_add (h u hu x hx) ?_)
      rw [abs_mul,abs_pow,mul_comm |B|]
      exact mul_le_mul hp hμ (abs_nonneg _) (sq_nonneg _)

/-- The small neighborhood is chosen before evaluating any curve. -/
theorem metric_positive {μ : MetricJet} {J : ℕ} (hJ : 1 ≤ J) (hc : finite_metric μ J)
    (h₀ : ∀ x ∈ K, μ 0 x = 1) {C : ℝ}
    (h : ∀ u : ℝ, |u| ≤ 1 → ∀ x ∈ K,
      |metricValue μ J x u - (μ 0 x + u * μ 1 x)| ≤ C*u^2) :
    ∀ᶠ u : ℝ in 𝓝 0, |u| ≤ 1 ∧ ∀ x ∈ K, 1/2 ≤ metricValue μ J x u := by
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hc 1 hJ)
  have ht : Continuous (fun u : ℝ => |u| * B + C*u^2) := by fun_prop
  have hn : ∀ᶠ u : ℝ in 𝓝 0, |u| * B + C*u^2 < 1/2 :=
    (ht.tendsto 0).eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [ball_mem_nhds (0:ℝ) zero_lt_one,hn] with u hu hu'
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at hu
  refine ⟨hu.le,?_⟩
  intro x hx
  have hm := hB x hx
  rw [Real.norm_eq_abs] at hm
  have ha : |u * μ 1 x| ≤ |u| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  have hl := (abs_le.mp (h u hu.le x hx)).1
  rw [h₀ x hx] at hl
  linarith [(abs_le.mp ha).1]

/-- A one-sided square-root inequality for the chord, retaining precisely
the linear coefficient from the eikonal identity. -/
theorem chord_majorant {p : Plane → ℝ} {e x v : Plane} {n d a C u : ℝ}
    (hd : 0 ≤ d) (he : ‖e‖ = 1) (hv : d • e = v)
    (hn : 1/2 ≤ n) (herr : |n - (1 + u*a)| ≤ C*u^2)
    (ht : 2 * fderiv ℝ p x e = a) :
    Real.sqrt n * ‖v‖ ≤ flux p e u x v + ((C/2)*d)*u^2 := by
  have hm : Real.sqrt n ≤ 1 + u*fderiv ℝ p x e + (C/2)*u^2 := by
    have hs := Real.sq_sqrt (show 0 ≤ n by linarith)
    have hl := (abs_le.mp herr).2
    rw [← ht] at hl
    nlinarith only [hs,hl,sq_nonneg (Real.sqrt n - 1)]
  rw [← hv,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,he,mul_one,flux,
    real_inner_smul_right,real_inner_self_eq_norm_sq,he,map_smul,smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right hm hd]

/-- The gradient of the affine phase in u overestimates the exact optical
speed by a factor 1 + (C+G)u². This holds for every tangent vector. -/
theorem curve_minorant {p : Plane → ℝ} {e x : Plane} {n a C G u : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (he : ‖e‖ = 1) (hn : 1/2 ≤ n)
    (herr : |n - (1 + u*a)| ≤ C*u^2) (ht : 2 * fderiv ℝ p x e = a)
    (hg : ‖grad p x‖^2 ≤ G) (v : Plane) :
    flux p e u x v ≤ (1 + (C+G)*u^2) * (Real.sqrt n * ‖v‖) := by
  let w := e + u • grad p x
  let b := (C+G)*u^2
  have hb : 0 ≤ b := by unfold b; positivity
  have hn' : 0 ≤ n := by linarith
  have hw : ‖w‖^2 = 1 + u*a + u^2 * ‖grad p x‖^2 := by
    unfold w
    have hcross : inner ℝ e (grad p x) = inner ℝ (grad p x) e := by rw [real_inner_comm]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hcross,he]
    rw [grad_eval,← ht, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hw' : ‖w‖^2 ≤ n + b := by
    unfold b
    nlinarith only [hw,(abs_le.mp herr).1,mul_le_mul_of_nonneg_left hg (sq_nonneg u)]
  have hh : n+b ≤ ((1+b)*Real.sqrt n)^2 := by
    rw [mul_pow,Real.sq_sqrt hn']
    nlinarith only [mul_le_mul_of_nonneg_right hn hb,mul_nonneg (sq_nonneg b) hn']
  have hu : ‖w‖ ≤ (1+b)*Real.sqrt n := by
    nlinarith only [hw'.trans hh,norm_nonneg w,
      show 0 ≤ (1+b)*Real.sqrt n by positivity]
  have heq : flux p e u x v = inner ℝ w v := by
    rw [flux,show w = e + u • grad p x from rfl,inner_add_left,real_inner_smul_left,grad_eval]
  rw [heq,← mul_assoc]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hu (norm_nonneg v)))

theorem sandwich_error {u d δ y R E : ℝ} (hu : |u| ≤ 1)
    (hR : 0 ≤ R) (hE : 0 ≤ E) (hd : 0 ≤ d)
    (hl : (d + u*δ)/(1+R*u^2) ≤ y) (hh : y ≤ d + u*δ + E*u^2) :
    |y - (d + u*δ)| ≤ (E + R*(d+|δ|+E))*u^2 := by
  have hu' : u^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hδ : u * δ ≤ |δ| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hu
  have hy : y ≤ d + |δ| + E := by
    linarith [mul_le_mul_of_nonneg_left hu' hE]
  rw [div_le_iff₀ (by positivity : 0 < 1 + R*u^2)] at hl
  apply abs_le.mpr
  constructor
  · nlinarith only [hl,mul_le_mul_of_nonneg_right hy
      (show 0 ≤ R*u^2 by positivity),mul_nonneg hE (sq_nonneg u)]
  · nlinarith only [hh,show 0 ≤ R*(d+|δ|+E)*u^2 by positivity]

/-- A genuine second-order error for the specified infimum. The proof
is pointwise in the family parameter h and permits arbitrary endpoints,
including coincident ones. -/
theorem distance_error {μ : MetricJet} {J : ℕ} (hJ : 1 ≤ J) (hc : finite_metric μ J)
    (h₀ : ∀ x ∈ K, μ 0 x = 1)
    {p : Plane → ℝ} (hp : regular p) {e : Plane} (he : ‖e‖ = 1)
    (ht : ∀ x ∈ K, 2 * fderiv ℝ p x e = μ 1 x)
    {z z' : Plane} (hz : z ∈ K) (hz' : z' ∈ K)
    (hv : ‖z'-z‖ • e = z'-z) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ u : ℝ in 𝓝 0,
      |diskDistance μ J z z' u - (‖z'-z‖ + u*(p z'-p z))| ≤ L*u^2 := by
  obtain ⟨C,hC,herr⟩ := metric_error hJ hc
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hp.grad_cont.norm.pow 2)
  have hg (x : Plane) (hx : x ∈ K) : ‖grad p x‖^2 ≤ |M| := by
    have hh := hM x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hh
    exact hh.trans (le_abs_self _)
  let R := C + |M|
  let E := (C/2)*‖z'-z‖
  have hR : 0 ≤ R := by unfold R; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨E + R*(‖z'-z‖ + |p z'-p z| + E),by positivity,?_⟩
  filter_upwards [metric_positive hJ hc h₀ herr] with u hu
  have hx (x : Plane) (h : x ∈ K) :
      |metricValue μ J x u - (1 + u * μ 1 x)| ≤ C*u^2 := by
    simpa only [h₀ x h] using herr u hu.1 x h
  have hv' : inner ℝ e (z'-z) = ‖z'-z‖ := by
    calc
      _ = inner ℝ e (‖z'-z‖ • e) := by rw [hv]
      _ = _ := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he]; ring
  have h := compare_distance hz hz' hp e (u := u) (E := E*u^2)
    (show 0 < 1+R*u^2 by positivity) (hc.evaluate u)
    (fun x h => curve_minorant hC (abs_nonneg M) he (hu.2 x h) (hx x h) (ht x h) (hg x h))
    (fun x h => chord_majorant (norm_nonneg _) he hv (hu.2 x h) (hx x h) (ht x h))
  rw [hv'] at h
  exact sandwich_error hu.1 hR hE (norm_nonneg _) h.1 h.2

/-- A local quadratic error gives the derivative of the distance itself.
The bound is used on both sides of zero and at zero. -/
theorem derivative_of_error {f : ℝ → ℝ} {a b L : ℝ}
    (hh : ∀ᶠ u : ℝ in 𝓝 0, |f u - (a + u*b)| ≤ L*u^2) :
    f 0 = a ∧ HasDerivAt f b 0 := by
  have hz : f 0 = a := by simpa [sub_eq_zero] using hh.self_of_nhds
  refine ⟨hz,hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Continuous (fun u : ℝ => L * |u|) := by fun_prop
  have he : ∀ᶠ u : ℝ in 𝓝 0, L * |u| < ε :=
    (hc.tendsto 0).eventually (Iio_mem_nhds (by simpa using hε))
  have hn : ∀ᶠ u : ℝ in 𝓝[≠] (0:ℝ), u ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds,hn]
    with u hu he' hn'
  have hid : (f u - a)/u - b = (f u - (a + u*b))/u := by
    field_simp
    <;> ring
  rw [Real.dist_eq,slope_def_field,hz,sub_zero,hid,abs_div,div_lt_iff₀ (abs_pos.mpr hn')]
  calc
    _ ≤ L*u^2 := hu
    _ = (L*|u|)*|u| := by rw [mul_assoc,← pow_two,sq_abs]
    _ < _ := mul_lt_mul_of_pos_right he' (abs_pos.mpr hn')

#print axioms finite_metric.evaluate
#print axioms metric_error
#print axioms metric_positive
#print axioms chord_majorant
#print axioms curve_minorant
#print axioms sandwich_error
#print axioms distance_error
#print axioms derivative_of_error
end Helmholtz.Concentration.BTwo
end
