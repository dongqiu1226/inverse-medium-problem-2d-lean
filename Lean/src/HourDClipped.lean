import HourDHalf
import ScBandAction
import ScFilterBump
import ScMollifierIntegral

/-!
The compact spatial cut of a one-sided propagator has the integrated
continuous kernel. We choose a smooth cut to avoid creating a jump
at the artificial boundary. It is identically one on the support of
the low multiplier and on the whole observation disk.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {U : ℝ → Op} {P X J : Op} {V : Kernel} {ω : ℝ → ℝ}
    {T h E L R S : ℝ} {η : Plane → ℝ}

def sandwichCut (X A : Op) := X.comp (A.comp X)

def clipField (η : Plane → ℝ) (K : SpatialKernel) (x y : Plane) :=
  (η x:ℂ) * (K x y * (η y:ℂ))

theorem clipped_l1 (hη : plateau η R S) (hx : spatial η X) (f : Signal) :
    Integrable (fun y => X f y) := by
  apply cutoff_l1 (isCompact_closedBall (0:Plane) S)
  filter_upwards [hx f] with y hy hs
  have ht : S < ‖y‖ := by simpa [Metric.mem_closedBall] using hs
  rw [hy,hη.2.2.2.2 _ ht.le,Complex.ofReal_zero,zero_mul]

theorem upper_bound (hc : joint V) (hb : ∀ t x y, ‖V t x y‖ ≤ L)
    (hw : Continuous ω) (hs : ∀ t, T ≤ |t| → ω t = 0) (h E : ℝ) :
    ∃ D : ℝ, ∀ x y, ‖upperTime h ω V E x y‖ ≤ D := by
  have hi : Integrable ω := by
    apply hw.integrable_of_hasCompactSupport
    exact (isCompact_Icc : IsCompact (Icc (-T) T)).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun t ht => abs_le.mp (le_of_not_gt
        (fun ha => ht (hs t ha.le)))) isClosed_Icc)
  refine ⟨‖Complex.I/(h:ℂ)‖ * (∫ t in Ioi (0:ℝ), |ω t| * L),?_⟩
  intro x y
  rw [upperTime,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine norm_integral_le_of_norm_le (hi.abs.mul_const L).integrableOn ?_
  filter_upwards with t
  change ‖oscillation h ω E t * V t x y‖ ≤ _
  rw [norm_mul,oscillation_norm]
  exact mul_le_mul_of_nonneg_left (hb _ _ _) (abs_nonneg _)

theorem matrix_to_kernel {K : SpatialKernel} (hη : plateau η R S) (hx : spatial η X)
    (hc : Continuous (Function.uncurry K)) (hb : ∀ x y, ‖K x y‖ ≤ L)
    (hmat : ∀ g f : Signal,
      Integrable (fun p : Pair => testDensity (X g) (X f) p * K p.1 p.2)
        ((volume : Measure Plane).prod volume) ∧
      inner ℂ (X g) (J (X f)) =
        ∫ p : Pair, testDensity (X g) (X f) p*K p.1 p.2 ∂volume.prod volume) :
    kernelAction (sandwichCut X J) (clipField η K) := by
  intro f
  let w (x : Plane) := ∫ y, K x y * X f y
  let v (x : Plane) := (η x:ℂ)*w x
  have hi := clipped_l1 hη hx f
  have hm : StronglyMeasurable (fun p : Pair => K p.1 p.2 * X f p.2) :=
    hc.stronglyMeasurable.mul ((Lp.stronglyMeasurable (X f)).comp_measurable measurable_snd)
  have hmeas : AEStronglyMeasurable v volume :=
    (Complex.continuous_ofReal.comp hη.1.continuous).aestronglyMeasurable.mul
      hm.integral_prod_right'.aestronglyMeasurable
  have hbd (x : Plane) (y : Plane) : ‖K x y * X f y‖ ≤ L*‖X f y‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)
  have hv (x : Plane) : ‖v x‖ ≤ ∫ y, L*‖X f y‖ := by
    unfold v
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hη.2.1 x).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hη.2.1 x).2).trans ?_
    exact norm_integral_le_of_norm_le (hi.norm.const_mul _) (Eventually.of_forall (hbd x))
  obtain ⟨_,u,hu⟩ := disk_signal hmeas hv (R := S) (fun x h => by
    simp [v,hη.2.2.2.2 _ h.le])
  have heq : sandwichCut X J f = u := by
    apply inner_separates
    intro g
    obtain ⟨hp,hg⟩ := hmat g f
    change inner ℂ g (X (J (X f))) = _
    rw [← spatial_symmetric hx,hg,integral_prod _ hp,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu,hx g] with x h₁ h₂
    rw [RCLike.inner_apply,h₁]
    unfold v w
    rw [mul_right_comm,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [testDensity,h₂,map_mul,Complex.conj_ofReal]
    ring
  filter_upwards [hu] with x h₁
  have ha : Integrable (fun y => K x y * X f y) := by
    refine (hi.norm.const_mul L).mono' ?_ (Eventually.of_forall (hbd x))
    exact ((hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable)
  have ht : (fun y => (η x:ℂ)*(K x y * X f y)) =ᵐ[volume]
      fun y => clipField η K x y * f y := by
    filter_upwards [hx f] with y hy
    rw [hy,clipField]
    ring
  exact ⟨(ha.const_mul _).congr ht,by rw [heq,h₁]; unfold v w; rw [← integral_const_mul,integral_congr_ae ht]⟩

set_option maxHeartbeats 800000 in
theorem masked_half (hη : plateau η R S) (hx : spatial η X)
    (hv : KernelOf V (fun t => (U t).comp P)) (hc : joint V)
    (hb : ∀ t x y, ‖V t x y‖ ≤ L)
    (hw : Continuous ω) (hs : ∀ t, T ≤ |t| → ω t = 0) (ht : 0 ≤ T)
    (hi : ∀ f, Continuous (cutDrive U h E ω (P f)))
    (hj : ∀ f, J f = halfResolvent U h E T ω (P f)) :
    kernelAction (sandwichCut X J) (clipField η (upperTime h ω V E)) := by
  obtain ⟨B,hB⟩ := upper_bound hc hb hw hs h E
  have hpair : Continuous (fun p : Pair => (E,p)) := continuous_const.prodMk continuous_id
  have hcont := (upper_joint hw hs hc h).comp hpair
  refine matrix_to_kernel (K := upperTime h ω V E) (J := J) (L := B) hη hx hcont hB ?_
  intro g f
  rw [hj]
  exact half_matrix hv hc hb hw hs ht hi (clipped_l1 hη hx g) (clipped_l1 hη hx f)

#print axioms clipped_l1
#print axioms upper_bound
#print axioms matrix_to_kernel
#print axioms masked_half
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
