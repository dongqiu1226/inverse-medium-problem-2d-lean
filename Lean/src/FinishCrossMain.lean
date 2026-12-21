import FinishUniform
import FinishCrossEarlyClosure
import HourBRows

/-! Class C. Theorem 1.1 and the common norms in Section 1
(main.tex 165–214). Use real coefficient derivatives, angular Fourier
frequency in the physical plane, and the actual pointwise maximum.
The constants are selected from the family before either representative
of the two far fields is supplied. -/
noncomputable section
namespace Helmholtz.Main
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
open Helmholtz.Data (Medium Plane Forward energyError uniformError)
open Helmholtz.HourD
open Helmholtz.Nontrapping.PhysicalPrior (C11 carrier Sobolev vacuum)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (Nontrapping)
open Helmholtz.Concentration.Shortening.Rounding.Trace (contrast lifted powerEnergy)
open Helmholtz.Simple.Upper (delta_bound delta_energy)
set_option maxHeartbeats 2400000

variable {M a b : ℝ} {u v : Medium} {S : Set Medium} {F : Forward}

def RealC11 (M : ℝ) (u : Medium) :=
  (∀ x, |u.n x - 1| ≤ M) ∧ ContDiff ℝ 1 u.n ∧
    ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ M*‖x-y‖

theorem prior_c11 (hM : 0 ≤ M) : C11 M u ↔ RealC11 M u := by
  constructor
  · intro h
    refine ⟨?_,raw_lip hM h⟩
    intro x
    simpa only [carrier,Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs]
      using h.1 x
  rintro ⟨hv,hd,hl⟩
  have der (x : Plane) : HasFDerivAt (carrier u)
      (Complex.ofRealCLM.comp (fderiv ℝ u.n x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      ((hd.differentiable one_ne_zero x).hasFDerivAt.sub_const 1)
  refine ⟨fun x => ?_,fun x => (der x).differentiableAt,?_⟩
  · simpa only [carrier,Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs]
      using hv x
  intro x y
  rw [(der y).fderiv,(der x).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _))
  intro z
  have h := ((fderiv ℝ u.n y - fderiv ℝ u.n x).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (hl y x) (norm_nonneg _))
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,← map_sub,
    Complex.ofRealCLM_apply,← Complex.ofReal_sub,Complex.norm_real] using h

/-- Sum of the three global bounds in the full Hölder norm. -/
def FullC11 (M : ℝ) (u : Medium) :=
  ContDiff ℝ 1 u.n ∧ ∃ A B D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D ∧ A+B+D ≤ M ∧
    (∀ x, |u.n x-1| ≤ A) ∧ (∀ x, ‖fderiv ℝ u.n x‖ ≤ B) ∧
    ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ D*‖x-y‖

theorem FullC11.to_prior (h : FullC11 M u) : RealC11 M u := by
  obtain ⟨hd,A,B,D,ha,hb,hd',hm,hf,hg,hl⟩ := h
  exact ⟨fun x => (hf x).trans (by linarith),hd,fun x y =>
    (hl x y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

theorem RealC11.full (h : RealC11 M u) (hm : 0 ≤ M) : FullC11 (5*M) u := by
  have hv := raw_lip hm ((prior_c11 hm).mpr h)
  exact ⟨h.2.1,M,3*M,M,hm,by positivity,hm,by linarith,h.1,
    JetLip.grad hm hv (Helmholtz.HourD.exterior u),h.2.2⟩

def PlaneH52 (M : ℝ) (u : Medium) :=
  let E := powerEnergy (5/2) (lifted (contrast u.n))
  Integrable E ∧ Real.sqrt (∫ ξ, E ξ) ≤ M

theorem prior_h52 (hM : 0 ≤ M) : Sobolev (5/2) M u ↔ PlaneH52 M u := by
  have he : lifted (contrast u.n) = Direct.Comparison.contrast u.n vacuum.n := by
    funext x
    simp [lifted,contrast,Direct.Comparison.contrast,vacuum]
  dsimp only [PlaneH52,Sobolev]
  rw [he,prior_transfer,prior_integral,Real.sqrt_le_iff,and_iff_right hM]

theorem physical_errors (u v : Medium) :
    Integrable (fun x => |u.n x - v.n x|^2) ∧
    energyError u v = Real.sqrt (∫ x, |u.n x - v.n x|^2) ∧
    (∀ x, |u.n x - v.n x| ≤ uniformError u v) ∧
    ∃ x ∈ Metric.closedBall (0:Plane) 1, uniformError u v = |u.n x - v.n x| := by
  obtain ⟨hi,he⟩ := delta_energy u v
  refine ⟨hi,?_,delta_bound u v,?_⟩
  · exact ((congrArg Real.sqrt he).trans (Real.sqrt_sq (norm_nonneg (u.l2-v.l2)))).symm
  have hn : (Metric.closedBall (0:Plane) 1).Nonempty :=
    ⟨0,Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:Plane) 1).exists_isMaxOn hn
    (u.cont.sub v.cont).abs.continuousOn
  refine ⟨x,hx,le_antisymm ?_ (delta_bound u v x)⟩
  have hp : ∀ᵐ y ∂(volume : Measure Plane), ‖(u.linf-v.linf) y‖ ≤ |u.n x-v.n x| := by
    filter_upwards [Lp.coeFn_sub u.linf v.linf,u.linf_ae,v.linf_ae] with y hy hu hv
    rw [hy,Pi.sub_apply,hu,hv,sub_sub_sub_cancel_right,Real.norm_eq_abs]
    rcases le_or_gt ‖y‖ 1 with h|h
    · exact hm (show y ∈ Metric.closedBall (0:Plane) 1 by
        rwa [Metric.mem_closedBall,dist_zero_right])
    rw [u.exterior y h.le,v.exterior y h.le,sub_self,abs_zero]
    exact abs_nonneg _
  unfold uniformError
  rw [Lp.norm_def,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hp)).trans_eq
    (ENNReal.toReal_ofReal (abs_nonneg _))

def FamilyHypotheses (S : Set Medium) (prior : ℝ → Medium → Prop) :=
  ∃ a b M : ℝ, 0 < a ∧ 0 ≤ M ∧
    (∀ n ∈ S, ∀ x, a ≤ n.n x ∧ n.n x ≤ b) ∧
    (∀ m ∈ limits S a b, Nontrapping m) ∧ (∀ n ∈ S, prior M n)

theorem escapes_of_limits (hb : ∀ n ∈ S, ∀ x, a ≤ n.n x ∧ n.n x ≤ b)
    (hn : ∀ m ∈ limits S a b, Nontrapping m) : Escapes S :=
  fun m hd hr => hn m ((SectionTwo.closure_iff hb m).mpr ⟨hd,hr⟩)

theorem family_c11 : FamilyHypotheses S FullC11 ↔ FamilyHypotheses S RealC11 := by
  constructor
  · rintro ⟨a,b,M,ha,hm,hb,he,h⟩
    exact ⟨a,b,M,ha,hm,hb,he,fun n hn => (h n hn).to_prior⟩
  rintro ⟨a,b,M,ha,hm,hb,he,h⟩
  exact ⟨a,b,5*M,ha,by positivity,hb,he,fun n hn => (h n hn).full hm⟩

def PhysicalStability :=
  ∀ S : Set Medium,
    (FamilyHypotheses S FullC11 → UniformRates S 2 (4/5) 2) ∧
    (FamilyHypotheses S PlaneH52 → UniformRates S (5/2) (3/4) (3/2))

theorem Paper.physical_nontrapping (P : Paper F) : PhysicalStability := by
  intro S
  constructor
  · intro h
    obtain ⟨a,b,M,ha,hM,hb,hn,hp⟩ := family_c11.mp h
    exact (P.uniform_nontrapping S a b M ha hb (escapes_of_limits hb hn) hM).1
      (fun u hu => (prior_c11 hM).mpr (hp u hu))
  rintro ⟨a,b,M,ha,hM,hb,hn,hp⟩
  exact (P.uniform_nontrapping S a b M ha hb (escapes_of_limits hb hn) hM).2
    (fun u hu => (prior_h52 hM).mpr (hp u hu))

#print axioms FullC11.to_prior
#print axioms RealC11.full
#print axioms family_c11
#print axioms prior_c11
#print axioms prior_h52
#print axioms physical_errors
#print axioms escapes_of_limits
#print axioms Paper.physical_nontrapping
end Helmholtz.Main
end
