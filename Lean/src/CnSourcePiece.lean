import CnPlanePair

/-!
Lemma 3.2. Each commutator term is a bounded compactly supported multiplier
times an actual L² field. This supplies both L² membership for the free
resolvent and the L¹ mass used in the Fourier moments.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent


def Piece (f : Field) (B : ℝ) :=
  MemLp f 2 volume ∧ Integrable f ∧ (∫ x, ‖f x‖) ≤ B

def Multiplier (w : Field) :=
  Continuous w ∧ ∀ x, 6 ≤ ‖x‖ → w x = 0

variable {u v w : Field} {A B : ℝ}

theorem Piece.congr (h : Piece u B) (he : u =ᵐ[volume] v) : Piece v B := by
  refine ⟨h.1.ae_eq he,h.2.1.congr he,?_⟩
  have he' : (fun x ↦ ‖u x‖) =ᵐ[volume] (fun x ↦ ‖v x‖) := he.fun_comp (fun z => ‖z‖)
  rw [← integral_congr_ae he']
  exact h.2.2

theorem Piece.add (h : Piece u A) (g : Piece v B) : Piece (u+v) (A+B) := by
  refine ⟨h.1.add g.1,h.2.1.add g.2.1,?_⟩
  have he := integral_mono (h.2.1.add g.2.1).norm (h.2.1.norm.add g.2.1.norm)
    (show (fun x ↦ ‖u x+v x‖) ≤ fun x ↦ ‖u x‖+‖v x‖ from fun x ↦ norm_add_le _ _)
  have hu := he.trans_eq (integral_add h.2.1.norm g.2.1.norm)
  exact hu.trans (add_le_add h.2.2 g.2.2)

theorem Piece.weaken (h : Piece u A) (he : A ≤ B) : Piece u B :=
  ⟨h.1,h.2.1,h.2.2.trans he⟩

theorem Multiplier.bound (h : Multiplier w) : ∃ B : ℝ, ∀ x, ‖w x‖ ≤ B := by
  have hs := isCompact_closedBall (0:Plane) 6
  obtain ⟨z,_,hz⟩ := hs.exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self (by norm_num)⟩ h.1.norm.continuousOn
  refine ⟨‖w z‖,?_⟩
  intro x
  rcases le_total 6 ‖x‖ with hx|hx
  · rw [h.2 x hx,norm_zero]
    exact norm_nonneg _
  · exact hz (show x ∈ Metric.closedBall (0:Plane) 6 by
      rw [Metric.mem_closedBall,dist_zero_right]; exact hx)

theorem Multiplier.control (h : Multiplier w) (f : Space) :
    Piece (fun x ↦ w x*f x) (diskNorm 6 w*‖f‖) := by
  obtain ⟨B,hB⟩ := h.bound
  have hm := h.1.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable
  obtain ⟨hi,he⟩ := local_product h.1 f h.2
  refine ⟨?_,hi.mono' hm (Eventually.of_forall fun _ ↦ (norm_mul _ _).le),?_⟩
  · apply (memLp_two_iff_integrable_sq_norm hm).mpr
    have hj := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp
      (Lp.memLp f)
    apply (hj.const_mul (B^2)).mono' (hm.norm.pow 2)
    filter_upwards with x
    simp only [Pi.pow_apply, Pi.mul_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x) _) (sq_nonneg _)
  · simpa only [norm_mul] using he

theorem Multiplier.central (h : Multiplier w) (hu : Continuous u) :
    Piece (w*u) (diskNorm 6 w*diskNorm 6 u) := by
  rw [disk_extension _ hu]
  refine (h.control (onBall 6 u hu)).congr ?_
  filter_upwards [ball_ae 6 u hu] with x hx
  rw [hx,Pi.mul_apply]
  by_cases hh : x ∈ ball 6
  · rw [Set.indicator_of_mem hh]
  · rw [h.2 x (by rw [mem_ball] at hh; linarith),zero_mul,zero_mul]

#print axioms Piece.congr
#print axioms Piece.add
#print axioms Piece.weaken
#print axioms Multiplier.bound
#print axioms Multiplier.control
#print axioms Multiplier.central

end Helmholtz.Direct.Comparison
end
