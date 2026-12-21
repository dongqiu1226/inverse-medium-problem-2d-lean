import WaDirect
import InxFreeJump

/-! Lemma 2.2, lines 482–484. Match the physical free convolution to the
truncated kernel used by the independent angular calculation. Only the
diagonal is discarded, by nonatomicity of plane volume. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)
variable {n m : Coef} {u F : Field} {k S : ℝ} {R G A : Resolvent}
open Helmholtz.Radial (Profile Relations Nicholson)
open Helmholtz.Direct.Comparison (freeKernel freeField FreeGreen Herglotz)
open Helmholtz.Optimality.AngularParity.Disk (green bessel)
open Helmholtz.Optimality.AngularParity.Disk.Wide.Regional (local_jump)
open Helmholtz.Direct.Cut (Jump)
variable {H : Profile} {W : Synthesis}

def ballSource (S : ℝ) (f : Ltwo) : Field := (ball S).indicator (fun x ↦ f x)

theorem ball_source_mem (S : ℝ) (f : Ltwo) : MemLp (ballSource S f) 2 volume :=
  (Lp.memLp f).indicator Metric.isOpen_ball.measurableSet

theorem ball_source_support (S : ℝ) (f : Ltwo) :
    tsupport (ballSource S f) ⊆ Metric.closedBall (0:Node) S := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  apply Metric.ball_subset_closedBall
  by_contra h
  exact hx (indicator_of_notMem h _)

theorem free_outgoing (h : FreeGreen H) (hk : 0 < k) (hS : 3/2 < S) (f : Ltwo) :
    OutgoingDisk 1 (freeField H k (ballSource S f)) (ballSource S f) k S := by
  have hi := ball_source_mem S f
  have hs := ball_source_support S f
  have hc : HasCompactSupport (ballSource S f) :=
    (isCompact_closedBall (0:Node) S).of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨hu,he,hr⟩ := h k hk _ hi hc
  exact ⟨hk,hS,contDiff_const,fun _ ↦ zero_lt_one,fun _ _ ↦ rfl,hu,hi,hs,he,hr⟩

theorem free_representation (hd : DiskUnique) (h : FreeGreen H) (hG : Canonical G 1 k S)
    (hk : 0 < k) (hS : 3/2 < S) (f : Ltwo) :
    ∀ᵐ x : Node, G f x = (ball S).indicator (freeField H k (ballSource S f)) x :=
  same_solution hd hG (free_outgoing h hk hS f) (ae_of_all _ (fun _ ↦ rfl))

theorem free_integral (H : Profile) (hk : 0 < k) (S : ℝ) (f : Ltwo) (x : Node) :
    (k:ℂ)^2 * freeField H k (ballSource S f) x =
      ∫ y, green H k ‖x-y‖ * f y ∂volume.restrict (ball S) := by
  unfold freeField
  rw [← integral_const_mul,← integral_indicator (show MeasurableSet (ball S) from
    Metric.isOpen_ball.measurableSet)]
  apply integral_congr_ae
  have hn : ∀ᵐ y : Node, y ≠ x := by
    apply ae_iff.mpr
    simp
  filter_upwards [hn] with y hy
  by_cases hb : y ∈ ball S
  · have hxy : ‖x-y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm)
    simp only [ballSource,indicator_of_mem hb,freeKernel,green,if_neg hxy,
      abs_of_nonneg (mul_nonneg hk.le (norm_nonneg (x-y))),norm_sub_rev y x]
    ring
  · simp [ballSource,indicator_of_notMem hb]

theorem free_cut_jump (d : Relations H) (h : Nicholson H)
    (hr : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    (hd : DiskUnique) (hf : FreeGreen H) (hk : 0 < k) (hS : 3/2 < S)
    (hG : Canonical G 1 k S) (hw : FreeSynthesis W k S) : Jump G W := by
  refine local_jump (S:=S) d h hr hk ?_ ?_ hw
  · intro f
    apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
    filter_upwards [free_representation hd hf hG hk hS f] with x hx hm
    rw [hx,indicator_of_mem (show x ∈ ball S from hm)]
    exact free_integral H hk S f x
  · intro f
    filter_upwards [free_representation hd hf hG hk hS f] with x hx hm
    rw [hx,indicator_of_notMem (show x ∉ ball S from hm)]

#print axioms ball_source_mem
#print axioms ball_source_support
#print axioms free_outgoing
#print axioms free_representation
#print axioms free_integral
#print axioms free_cut_jump
end Helmholtz.WaveWindow.Control
end
