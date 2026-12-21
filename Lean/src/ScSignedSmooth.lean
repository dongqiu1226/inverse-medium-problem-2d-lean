import ScKernelShift

/-!
Section 4, lines 772–779. Application of the ordinary
test-function rule to the signed two-radius average. Repeated
real directional derivatives are used for the multiindices.
Constants may depend on the fixed directions, never on h or n.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Metric


def comb (a b c d : ℝ) := (2/3:ℝ)*(a+b) - (1/6:ℝ)*(c+d)

def mix (a b c d : ScalarField) : ScalarField :=
  fun x => comb (a x) (b x) (c x) (d x)

theorem comb_bound {a b c d B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hc : |c| ≤ B) (hd : |d| ≤ B) : |comb a b c d| ≤ 2*B := by
  obtain ⟨a₁,a₂⟩ := abs_le.mp ha
  obtain ⟨b₁,b₂⟩ := abs_le.mp hb
  obtain ⟨c₁,c₂⟩ := abs_le.mp hc
  obtain ⟨d₁,d₂⟩ := abs_le.mp hd
  rw [comb,abs_le]
  constructor <;> linarith

theorem comb_sub (a b c d e f g j : ℝ) :
    comb a b c d - comb e f g j = comb (a-e) (b-f) (c-g) (d-j) := by
  unfold comb
  ring

theorem comb_same (a : ℝ) : comb a a a a = a := by unfold comb; ring

theorem mix_smooth {a b c d : ScalarField} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (mix a b c d) := by
  exact (contDiff_const.mul (ha.add hb)).sub (contDiff_const.mul (hc.add hd))

theorem step_smooth {a : ScalarField} (ha : ContDiff ℝ ∞ a) (v : Plane) :
    ContDiff ℝ ∞ (step a v) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  exact h.clm_apply contDiff_const

theorem along_smooth {a : ScalarField} (ha : ContDiff ℝ ∞ a) (vs : List Plane) :
    ContDiff ℝ ∞ (along a vs) := by
  induction vs with
  | nil => exact ha
  | cons v vs ih => exact step_smooth ih _

theorem step_mix {a b c d : ScalarField} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (v : Plane) :
    step (mix a b c d) v = mix (step a v) (step b v) (step c v) (step d v) := by
  funext x
  have hab := (((ha.differentiable (by simp)) x).hasFDerivAt.add
    ((hb.differentiable (by simp)) x).hasFDerivAt).const_mul (2/3:ℝ)
  have hcd := (((hc.differentiable (by simp)) x).hasFDerivAt.add
    ((hd.differentiable (by simp)) x).hasFDerivAt).const_mul (1/6:ℝ)
  have h := congrArg (fun L : Plane →L[ℝ] ℝ => L v) (hab.sub hcd).fderiv
  exact h

theorem along_mix {a b c d : ScalarField} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (vs : List Plane) :
    along (mix a b c d) vs = mix (along a vs) (along b vs) (along c vs) (along d vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [along,ih,step_mix (along_smooth ha _) (along_smooth hb _)
      (along_smooth hc _) (along_smooth hd _)]
    rfl

variable {μ : Measure Plane} [IsProbabilityMeasure μ] {k n : ScalarField}
variable {D r : ℝ}

theorem mixed_integral {a b c d : ScalarField} (ha : Integrable a μ)
    (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ) :
    (∫ y, comb (a y) (b y) (c y) (d y) ∂μ) =
      comb (∫ y, a y ∂μ) (∫ y, b y ∂μ) (∫ y, c y ∂μ) (∫ y, d y ∂μ) := by
  unfold comb
  rw [integral_sub (show Integrable (fun y => 2/3 * (a y + b y)) μ from (ha.add hb).const_mul (2/3:ℝ)) (show Integrable (fun y => 1/6 * (c y + d y)) μ from (hc.add hd).const_mul (1/6:ℝ)),
    integral_const_mul,integral_const_mul,integral_add ha hb,integral_add hc hd]

theorem mollify_rep (hk : BaseKernel μ k) (hn : FirstBound n D) (r : ℝ) :
    mollify μ r n = mix (average k (r/2) n) (average k (-(r/2)) n)
      (average k r n) (average k (-r) n) := by
  funext x
  have hi (t : ℝ) : Integrable (fun y => n (x+t • y)) μ := by
    have hc := hn.cd.continuous.comp (continuous_const.add
      (show Continuous (fun y : Plane => t • y) from by fun_prop) : Continuous (fun y : Plane => x+t • y))
    exact (integrable_const D).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hn.bound (x+t • y))
  simp only [mix,average_action hk (first_bounded hn)]
  rw [← mixed_integral (hi _) (hi _) (hi _) (hi _)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [stencil,central,comb,neg_smul,smul_smul,sub_eq_add_neg,
    show (1/2:ℝ)*r = r/2 by ring]
  ring

theorem average_smooth (api : TestConvolution) (hk : BaseKernel μ k)
    (hn : FirstBound n D) (hr : r ≠ 0) : ContDiff ℝ ∞ (average k r n) :=
  (api k hk.test n (first_bounded hn) r hr).1

theorem mollify_smooth (api : TestConvolution) (hk : BaseKernel μ k)
    (hn : FirstBound n D) (hr : 0 < r) : ContDiff ℝ ∞ (mollify μ r n) := by
  rw [mollify_rep hk hn]
  apply mix_smooth <;> apply average_smooth api hk hn <;> linarith


theorem mollify_derivative (api : TestConvolution) (hk : BaseKernel μ k)
    (hn : FirstBound n D) (hr : 0 < r) (v : Plane) :
    step (mollify μ r n) v =
      mix (average k (r/2) (step n v)) (average k (-(r/2)) (step n v))
        (average k r (step n v)) (average k (-r) (step n v)) := by
  have ha (t : ℝ) (ht : t ≠ 0) : step (average k t n) v = average k t (step n v) :=
    funext (derivative_on_datum api hk hn ht v)
  have hu := average_smooth api hk hn (r := r/2) (by linarith)
  have hv := average_smooth api hk hn (r := -(r/2)) (by linarith)
  have hw := average_smooth api hk hn (r := r) hr.ne'
  have hz := average_smooth api hk hn (r := -r) (by linarith)
  rw [mollify_rep hk hn,step_mix hu hv hw hz,ha (r/2) (by linarith),
    ha (-(r/2)) (by linarith),ha r hr.ne',ha (-r) (by linarith)]

def derivativeCost (k : ScalarField) (D : ℝ) (v : Plane) (vs : List Plane) :=
  2 * 2^vs.length * ((∫ y, |along k vs y|) * (D * ‖v‖))

theorem mollify_higher (api : TestConvolution) (hk : BaseKernel μ k)
    (hn : FirstBound n D) (hr : 0 < r) (v : Plane) (vs : List Plane) (x : Plane) :
    |along (step (mollify μ r n) v) vs x| ≤ derivativeCost k D v vs * (r⁻¹)^vs.length := by
  have ha (t : ℝ) (ht : t ≠ 0) : ContDiff ℝ ∞ (average k t (step n v)) :=
    (api _ hk.test _ (step_first hn v) t ht).1
  have hu := ha (r/2) (by linarith)
  have hv := ha (-(r/2)) (by linarith)
  have hw := ha r hr.ne'
  have hz := ha (-r) (by linarith)
  let Z := (∫ y, |along k vs y|) * (D * ‖v‖)
  have hD : 0 ≤ D := (abs_nonneg (n 0)).trans (hn.bound 0)
  have hZ : 0 ≤ Z := mul_nonneg (integral_nonneg (fun _ => abs_nonneg _))
    (mul_nonneg hD (norm_nonneg _))
  have bound (t : ℝ) (ht : r/2 ≤ |t|) :
      |along (average k t (step n v)) vs x| ≤ (2*r⁻¹)^vs.length * Z := by
    have hp : 0 < |t| := by linarith
    have ht' := abs_pos.mp hp
    have he : step (average k t n) v = average k t (step n v) :=
      funext (derivative_on_datum api hk hn ht' v)
    rw [← he]
    refine (along_average api hk hn ht' v vs x).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hZ)
    rw [show 2*r⁻¹ = (r/2)⁻¹ by field_simp]
    simpa only [one_div] using one_div_le_one_div_of_le (by linarith : 0 < r/2) ht
  rw [mollify_derivative api hk hn hr,along_mix hu hv hw hz,mix]
  refine (comb_bound (bound (r/2) (by rw [abs_of_pos (by linarith)]))
    (bound (-(r/2)) (by rw [abs_neg,abs_of_pos (by linarith)]))
    (bound r (by rw [abs_of_pos hr]; linarith))
    (bound (-r) (by rw [abs_neg,abs_of_pos hr]; linarith))).trans_eq ?_
  unfold derivativeCost Z
  rw [mul_pow]
  ring

theorem mollify_higher_scale (api : TestConvolution) (hk : BaseKernel μ k)
    (hn : FirstBound n D) {h : ℝ} (hh : 0 < h) (v : Plane) (vs : List Plane) (x : Plane) :
    |along (step (mollify μ (h ^ (39/40:ℝ)) n) v) vs x| ≤
      derivativeCost k D v vs * h ^ (-(39/40:ℝ)*(vs.length:ℝ)) := by
  have ht := mollify_higher api hk hn (r := h ^ (39/40:ℝ)) (by positivity) v vs x
  rw [Real.rpow_mul hh.le,Real.rpow_neg hh.le,Real.rpow_natCast]
  exact ht

#print axioms comb_bound
#print axioms comb_sub
#print axioms comb_same
#print axioms mix_smooth
#print axioms step_smooth
#print axioms along_smooth
#print axioms step_mix
#print axioms along_mix
#print axioms mixed_integral
#print axioms mollify_rep
#print axioms average_smooth
#print axioms mollify_smooth
#print axioms mollify_derivative
#print axioms mollify_higher
#print axioms mollify_higher_scale

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
