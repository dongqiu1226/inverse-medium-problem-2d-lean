import WaBilinear

/-! Lemma 3.1. Bounded multiplication on the concrete whole-space L². This
is also used for the contrast in Lemma 2.2. -/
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
open Helmholtz.Direct.Comparison (Here LocalEquation OriginalMedium zeroTest L2Lift)
open Helmholtz.Concentration.LocalResolvent (lap)
open InnerProductSpace (toDual)

variable {b : Field} {M : ℝ}

theorem multiply_mem (hb : Continuous b) (hM : ∀ x, ‖b x‖ ≤ M) (u : Ltwo) :
    MemLp (fun x ↦ b x*u x) 2 volume := by
  apply (Lp.memLp ((M:ℂ) • u)).of_le (hb.aestronglyMeasurable.mul (Lp.memLp u).1)
  filter_upwards [Lp.coeFn_smul (M:ℂ) u] with x hx
  rw [hx,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hM x).trans (le_abs_self _)) (norm_nonneg _)

def multiplyValue (hb : Continuous b) (hM : ∀ x, ‖b x‖ ≤ M) (u : Ltwo) : Ltwo :=
  (multiply_mem hb hM u).toLp _

theorem multiply_value (hb : Continuous b) (hM : ∀ x, ‖b x‖ ≤ M) (u : Ltwo) :
    ∀ᵐ x : Node, multiplyValue hb hM u x = b x*u x :=
  (multiply_mem hb hM u).coeFn_toLp

def linearMultiply (hb : Continuous b) (hM : ∀ x, ‖b x‖ ≤ M) : Ltwo →ₗ[ℂ] Ltwo where
  toFun := multiplyValue hb hM
  map_add' := by
    intro u v
    apply Lp.ext
    filter_upwards [multiply_value hb hM (u+v),multiply_value hb hM u,
      multiply_value hb hM v,Lp.coeFn_add u v,
      Lp.coeFn_add (multiplyValue hb hM u) (multiplyValue hb hM v)] with x h h₁ h₂ h₃ h₄
    rw [h,h₃,h₄,Pi.add_apply,Pi.add_apply,h₁,h₂,mul_add]
  map_smul' := by
    intro c u
    apply Lp.ext
    filter_upwards [multiply_value hb hM (c • u),multiply_value hb hM u,
      Lp.coeFn_smul c u,Lp.coeFn_smul c (multiplyValue hb hM u)] with x h h₁ h₂ h₃
    change multiplyValue hb hM (c • u) x = (c • multiplyValue hb hM u) x
    rw [h,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₁,smul_eq_mul,smul_eq_mul]
    ring

theorem multiply_size (hb : Continuous b) (hM : ∀ x, ‖b x‖ ≤ M) (u : Ltwo) :
    ‖linearMultiply hb hM u‖ ≤ M*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiply_value hb hM u] with x hx
  change ‖multiplyValue hb hM u x‖ ≤ _
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

def multiply (hb : Continuous b) (hM : ∀ x, ‖b x‖ ≤ M) : Resolvent :=
  (linearMultiply hb hM).mkContinuous M (multiply_size hb hM)

theorem multiply_ae (hb : Continuous b) (hM : ∀ x, ‖b x‖ ≤ M) (u : Ltwo) :
    ∀ᵐ x : Node, multiply hb hM u x = b x*u x := multiply_value hb hM u

theorem multiply_bound (hb : Continuous b) (hM : ∀ x, ‖b x‖ ≤ M) (u : Ltwo) :
    ‖multiply hb hM u‖ ≤ M*‖u‖ := multiply_size hb hM u

#print axioms multiply_mem
#print axioms multiply_value
#print axioms multiply_size
#print axioms multiply_ae
#print axioms multiply_bound
end Helmholtz.WaveWindow.Control
end
