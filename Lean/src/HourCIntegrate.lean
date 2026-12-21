import HourCMomentum

/-!
Differentiation under the compact momentum integral with a continuous
coefficient. The coefficient is the Fourier sample of an arbitrary
L² input. No derivative in the momentum variable of that sample is
required, even to obtain all spatial derivatives.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow

def momentumDisk := Metric.closedBall (0:ℂ) 2

theorem compact_momentum : IsCompact momentumDisk := isCompact_closedBall _ _

section Parameter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V]
    {g : ℂ × ℂ → V} {m : ℂ → ℂ}

def firstVar (g : ℂ × ℂ → V) (p : ℂ × ℂ) : ℂ →L[ℝ] V :=
  (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)

def superpose (g : ℂ × ℂ → V) (m : ℂ → ℂ) (z : ℂ) :=
  ∫ ζ in momentumDisk, m ζ • g (z,ζ)

theorem first_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (firstVar g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem first_derivative (hg : ContDiff ℝ ∞ g) (z ζ : ℂ) :
    HasFDerivAt (fun x => g (x,ζ)) (firstVar g (z,ζ)) z :=
  ((hg.differentiable (by simp) (z,ζ)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) z ζ))

theorem Super_integrable (hg : ContDiff ℝ ∞ g) (hm : Continuous m) (z : ℂ) :
    IntegrableOn (fun ζ => m ζ • g (z,ζ)) momentumDisk :=
  ((hm.smul (hg.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn).integrableOn_compact compact_momentum

theorem Super_derivative (hg : ContDiff ℝ ∞ g) (hm : Continuous m) (z : ℂ) :
    HasFDerivAt (superpose g m) (superpose (firstVar g) m z) z := by
  have hn : Continuous (fun p : ℂ × ℂ => m p.2 • firstVar g p) :=
    (hm.comp continuous_snd).smul (first_smooth hg).continuous
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod compact_momentum).exists_bound_of_continuousOn
    hn.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y ζ => m ζ • g (y,ζ)) (F' := fun y ζ => m ζ • firstVar g (y,ζ))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds z zero_lt_one)
    (Eventually.of_forall (fun y => (Super_integrable hg hm y).aestronglyMeasurable))
    (Super_integrable hg hm z) (Super_integrable (first_smooth hg) hm z).aestronglyMeasurable
    ?_ (integrableOn_const compact_momentum.measure_lt_top.ne) ?_
  · filter_upwards [ae_restrict_mem compact_momentum.measurableSet] with ζ hζ y hy
    exact hC (y,ζ) ⟨hy,hζ⟩
  exact ae_of_all _ (fun ζ y _ => (first_derivative hg y ζ).const_smul (m ζ))

theorem superpose_smooth (hg : ContDiff ℝ ∞ g) (hm : Continuous m) :
    ContDiff ℝ ∞ (superpose g m) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing V with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr (fun x => (Super_derivative hg hm x).continuousAt)
  | succ n ih =>
    have he : fderiv ℝ (superpose g m) = superpose (firstVar g) m :=
      funext fun x => (Super_derivative hg hm x).fderiv
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,he]
    exact ⟨fun x => (Super_derivative hg hm x).differentiableAt,by simp,ih (first_smooth hg)⟩

end Parameter

theorem superpose_diff {g : ℂ × ℂ → ℂ} {m : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hm : Continuous m) (z e : ℂ) :
    fderiv ℝ (superpose g m) z e =
      ∫ ζ in momentumDisk, m ζ * fderiv ℝ (fun y => g (y,ζ)) z e := by
  rw [(Super_derivative hg hm z).fderiv,superpose,
    ContinuousLinearMap.integral_apply (Super_integrable (first_smooth hg) hm z)]
  apply integral_congr_ae
  refine ae_of_all _ (fun ζ => ?_)
  dsimp only
  rw [(first_derivative hg z ζ).fderiv]
  rfl

#print axioms superpose_smooth
#print axioms superpose_diff
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
