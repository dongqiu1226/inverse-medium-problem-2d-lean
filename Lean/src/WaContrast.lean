import WaCutFamily

/-! Lemma 2.2, lines 445 and 482–484. Multiplication by real contrasts and
its continuity in the coefficient. Every operator acts on the same L². -/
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

def Contrast (n m : Coef) (A : Resolvent) : Prop :=
  ∀ f : Ltwo, ∀ᵐ x : Node, A f x = ((n x:ℂ)-(m x:ℂ))*f x

def strength (k : ℝ) (A : Resolvent) : Resolvent := (k:ℂ)^2 • A

theorem Contrast.flip (hA : Contrast n m A) : Contrast m n (-A) := by
  intro f
  change ∀ᵐ x : Node, (-A f) x = _
  filter_upwards [hA f,Lp.coeFn_neg (A f)] with x hx hy
  rw [hy,Pi.neg_apply,hx]
  ring

theorem contrast_action (hA : Contrast n m A) (k : ℝ) (f : Ltwo) :
    ∀ᵐ x : Node, strength k A f x = (k:ℂ)^2*((n x:ℂ)-(m x:ℂ))*f x := by
  change ∀ᵐ x : Node, (((k:ℂ)^2) • (A f)) x = _
  filter_upwards [hA f,Lp.coeFn_smul ((k:ℂ)^2) (A f)] with x hx hy
  rw [hy,Pi.smul_apply,smul_eq_mul,hx]
  ring

theorem contrast_norm {B : Resolvent} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : Contrast n 1 A) (hB : Contrast m 1 B)
    (h : ∀ x : Node, |n x-m x| ≤ δ) : ‖A-B‖ ≤ δ := by
  apply (A-B).opNorm_le_bound hδ
  intro f
  change ‖A f - B f‖ ≤ δ*‖f‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hA f,hB f,Lp.coeFn_sub (A f) (B f)] with x ha hb hs
  rw [hs,Pi.sub_apply,ha,hb,show ((n x:ℂ)-((1:Coef) x:ℂ))*f x -
    ((m x:ℂ)-((1:Coef) x:ℂ))*f x = ((n x-m x:ℝ):ℂ)*f x by push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem contrast_tendsto {p : ℕ → Coef} {B : ℕ → Resolvent} (hp : TendsOnThree p m)
    (hm : flatOutside m (3/2)) (hf : ∀ i, flatOutside (p i) (3/2))
    (hA : Contrast m 1 A) (hB : ∀ i, Contrast (p i) 1 (B i)) :
    Tendsto B atTop (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hp (ε/2) (by positivity)] with i hi
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply contrast_norm (by positivity) (hB i) hA
  intro x
  rcases le_or_gt ‖x‖ 3 with h | h
  · exact (hi x h).1
  · rw [hm x (by linarith),hf i x (by linarith),sub_self,abs_zero]
    positivity

#print axioms Contrast.flip
#print axioms contrast_action
#print axioms contrast_norm
#print axioms contrast_tendsto
end Helmholtz.WaveWindow.Control
end
