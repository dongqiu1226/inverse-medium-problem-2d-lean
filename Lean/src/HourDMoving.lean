import HourDCircle
import ScFilterBump

/-!
Continuity of the Hankel evaluation functional. A uniform majorant
centered at the observation point cannot be used when that point
moves. We instead translate a positive compactly supported majorant.
Its L¹ mass is invariant. Truncating the difference of the majorant
and the squared error reduces the argument to ordinary dominated
convergence with one fixed majorant.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Radial Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (plateau_exists)
namespace Helmholtz.HourD

theorem moving_dominated {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {q : X} {g : X → Plane → ℝ} {M : ℝ} {d : X → Plane → ℝ}
    (hg : ∀ z, Integrable (g z)) (hm : ∀ z, (∫ y, g z y) = M)
    (hn : ∀ z y, 0 ≤ g z y)
    (hc : ∀ᵐ y : Plane, ContinuousAt (fun z => g z y) q)
    (hd : ∀ᶠ z in 𝓝 q, AEStronglyMeasurable (d z) volume ∧
      ∀ y, 0 ≤ d z y ∧ d z y ≤ g z y)
    (ht : ∀ᵐ y : Plane, Tendsto (fun z => d z y) (𝓝 q) (𝓝 0)) :
    Tendsto (fun z => ∫ y, d z y) (𝓝 q) (𝓝 0) := by
  let f (z : X) (y : Plane) := min (g q y) (g z y-d z y)
  have hmeas : ∀ᶠ z in 𝓝 q, AEStronglyMeasurable (f z) volume := by
    filter_upwards [hd] with z hz
    exact ((hg q).aemeasurable.min ((hg z).aemeasurable.sub hz.1.aemeasurable)).aestronglyMeasurable
  have hbound : ∀ᶠ z in 𝓝 q, ∀ᵐ y : Plane, ‖f z y‖ ≤ g q y := by
    filter_upwards [hd] with z hz
    filter_upwards with y
    rw [Real.norm_of_nonneg (show 0 ≤ f z y from le_min (hn q y) (sub_nonneg.mpr (hz.2 y).2))]
    exact min_le_left _ _
  have hlim : Tendsto (fun z => ∫ y, f z y) (𝓝 q) (𝓝 M) := by
    rw [← hm q]
    apply tendsto_integral_filter_of_dominated_convergence (g q) hmeas hbound (hg q)
    filter_upwards [hc,ht] with y hy hv
    simpa only [sub_zero,min_self] using
      (tendsto_const_nhds (x := g q y)).min (hy.tendsto.sub hv)
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun z => M - ∫ y, f z y) (𝓝 q) (𝓝 0)
    from by simpa only [sub_self] using (tendsto_const_nhds (x := M)).sub hlim)
  · filter_upwards [hd] with z hz
    exact integral_nonneg (fun y => (hz.2 y).1)
  · filter_upwards [hd,hmeas,hbound] with z hz hf hb
    have hi := (hg q).mono' hf hb
    have hj : Integrable (d z) := (hg z).mono' hz.1 (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hz.2 y).1]
      exact (hz.2 y).2)
    rw [← hm z,← integral_sub (hg z) hi]
    exact integral_mono hj ((hg z).sub hi) (fun y => le_sub_comm.mpr (min_le_right _ _))

variable {H : Profile} {S : ℝ}

theorem local_majorant (h : Nicholson H) {K T : ℝ} (hK : 0 < K) (hT : 0 < T) :
    ∃ G : Plane → ℝ, Integrable G ∧ (∀ y, 0 ≤ G y) ∧
      (∀ y : Plane, y ≠ 0 → ContinuousAt G y) ∧
      ∀ k, 0 < k → k ≤ K → ∀ x y : Plane, ‖y-x‖ ≤ T →
        ‖freqKernel H k (x,y)‖^2 ≤ G (y-x) := by
  obtain ⟨ψ,hψ⟩ := plateau_exists hT (show T < T+1 by linarith)
  let A := K^4*‖H 0 0‖^2
  let B := K^3/4
  let G (y : Plane) := ψ y * (A + B*‖y‖⁻¹)
  have hn (y) : 0 ≤ G y := mul_nonneg (hψ.2.1 y).1 (by unfold A B; positivity)
  refine ⟨G,?_,hn,?_,?_⟩
  · have hi : Integrable (fun y : Plane => ‖y‖⁻¹) (volDisk (T+1)) := by
      simpa using (scaled_singular (show 0 < T+1 by positivity) (0 : Plane)).1
    have hg := (integrable_indicator_iff
      (show MeasurableSet (ball (T+1)) from measurableSet_ball)).mpr
        (show Integrable (fun y : Plane => A+B*‖y‖⁻¹) (volDisk (T+1)) from
          (integrable_const _).add (hi.const_mul _))
    have hG : Measurable G := hψ.1.continuous.measurable.mul (by fun_prop)
    refine hg.mono' hG.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (hn y)]
    by_cases hy : y ∈ ball (T+1)
    · rw [indicator_of_mem hy]
      exact mul_le_of_le_one_left (by unfold A B; positivity) (hψ.2.1 y).2
    simp [G,hy,hψ.2.2.2.2 y (le_of_not_gt (mt mem_ball.mpr hy))]
  · intro y hy
    exact hψ.1.continuous.continuousAt.mul (continuousAt_const.add
      (continuousAt_const.mul (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hy))))
  · intro k hk hu x y hxy
    simpa only [G,A,B,kernelEnvelope,norm_sub_rev x y,hψ.2.2.2.1 _ hxy,one_mul] using
      freqKernel_bound h hk hu (x,y)

def shiftedDiff (H : Profile) (S : ℝ) (q z : Plane × ℝ) (y : Plane) :=
  (ball S).indicator (fun w => ‖freqKernel H z.2 (z.1,w)-freqKernel H q.2 (q.1,w)‖^2) y

theorem moving_row (h : Nicholson H) (d : Relations H) (hS : 0 < S)
    (q : Plane × ℝ) (hk : 0 < q.2) :
    Tendsto (fun z : Plane × ℝ => ∫ y, shiftedDiff H S q z y) (𝓝 q) (𝓝 0) := by
  let T := S + ‖q.1‖ + 1
  obtain ⟨G,hi,hn,hc,hg⟩ := local_majorant h (show 0 < q.2+1 by positivity)
    (show 0 < T by unfold T; positivity)
  let g (z : Plane × ℝ) (y : Plane) := 2*G (y-z.1)+2*G (y-q.1)
  have h₁ (z : Plane × ℝ) : Integrable (g z) :=
    ((hi.comp_sub_right z.1).const_mul 2).add ((hi.comp_sub_right q.1).const_mul 2)
  refine moving_dominated (M := 2*(∫ y, G y)+2*(∫ y, G y)) h₁ ?_
    (fun z y => add_nonneg (mul_nonneg (by norm_num) (hn _))
      (mul_nonneg (by norm_num) (hn _))) ?_ ?_ ?_
  · intro z
    rw [show g z = fun y => 2*G (y-z.1)+2*G (y-q.1) by rfl,
      integral_add ((hi.comp_sub_right z.1).const_mul 2) ((hi.comp_sub_right q.1).const_mul 2),
      integral_const_mul,integral_const_mul,integral_sub_right_eq_self,integral_sub_right_eq_self]
  · filter_upwards [show ∀ᵐ y : Plane, y ≠ q.1 from ae_iff.mpr (by simp)] with y hy
    exact (continuousAt_const.mul ((hc _ (sub_ne_zero.mpr hy)).comp (f := fun z : Plane × ℝ => y-z.1) (x := q)
      (continuousAt_const.sub continuousAt_fst))).add continuousAt_const
  · have he : ∀ᶠ z : Plane × ℝ in 𝓝 q,
        0 < z.2 ∧ z.2 < q.2+1 ∧ ‖z.1‖ < ‖q.1‖+1 :=
      (continuousAt_snd.eventually (Ioi_mem_nhds hk)).and
        ((continuousAt_snd.eventually (Iio_mem_nhds (by linarith : q.2 < q.2+1))).and
          (continuousAt_fst.norm.eventually (Iio_mem_nhds (by linarith : ‖q.1‖ < ‖q.1‖+1))))
    filter_upwards [he] with z hz
    have hm (w : Plane × ℝ) (hw : 0 < w.2) :
        Measurable (fun y => freqKernel H w.2 (w.1,y)) :=
      (freqKernel_meas d hw).comp (measurable_const.prodMk measurable_id)
    refine ⟨((((hm z hz.1).sub (hm q hk)).norm.pow_const 2).indicator
      (show MeasurableSet (ball S) from measurableSet_ball)).aestronglyMeasurable,?_⟩
    intro y
    by_cases hy : y ∈ ball S
    · have hy' := mem_ball.mp hy
      have h₂ := hg _ hz.1 hz.2.1.le z.1 y
        (by unfold T; linarith [norm_sub_le y z.1,hz.2.2])
      have h₃ := hg _ hk (by linarith) q.1 y (by unfold T; linarith [norm_sub_le y q.1])
      rw [shiftedDiff,indicator_of_mem hy]
      refine ⟨sq_nonneg _,?_⟩
      unfold g
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
      nlinarith [sq_nonneg (‖freqKernel H z.2 (z.1,y)‖-‖freqKernel H q.2 (q.1,y)‖)]
    · simp only [shiftedDiff,indicator_of_notMem hy,g,le_refl,true_and]
      exact add_nonneg (mul_nonneg (by norm_num) (hn _)) (mul_nonneg (by norm_num) (hn _))
  · filter_upwards [show ∀ᵐ y : Plane, y ≠ q.1 from ae_iff.mpr (by simp)] with y hy
    by_cases hs : y ∈ ball S
    · have ht : ContinuousAt (fun z : Plane × ℝ => freqKernel H z.2 (z.1,y)) q := by
        have hp := mul_pos hk (norm_sub_pos_iff.mpr hy)
        exact ((Complex.continuous_ofReal.comp continuous_snd).pow 2).continuousAt.mul
          (continuousAt_const.mul ((d.1 _ hp).continuousAt.comp (f := fun z : Plane × ℝ => z.2 * ‖y-z.1‖) (x := q)
            (continuousAt_snd.mul (continuousAt_const.sub continuousAt_fst).norm)))
      simpa only [shiftedDiff,indicator_of_mem hs,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),OfNat.ofNat_ne_zero,
        not_false_eq_true] using
        ((ht.tendsto.sub (tendsto_const_nhds (x := freqKernel H q.2 (q.1,y)))).norm.pow 2)
    simp only [shiftedDiff,indicator_of_notMem hs]
    exact tendsto_const_nhds

#print axioms moving_dominated
#print axioms moving_row
end Helmholtz.HourD
end
