import CnWeakInterior

/-!
Only the part of Lemma 3.1 used by Proposition 3.3 is projected here:
analyticity after inclusion into L²(B₆), the full H² bound, and the equation
on the entire open disk. The proof of H²-valued holomorphy remains a separate
requirement in Lemma 3.1 itself. The harmonic datum needs no global regularity.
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


def LiftedDisk (F : ℂ → Field) (h : ∀ z, Continuous (F z)) (z : ℂ) :=
  onBall 6 (F z) (h z)

def EntireFamily (n : Medium) (H : Field) (D T : ℝ) (F : ℂ → Field) : Prop :=
  ∃ h : ∀ z, Continuous (F z), Differentiable ℂ (LiftedDisk F h) ∧
    (∀ᵐ x : Plane, ‖x‖ < 6 → F 0 x = H x) ∧
    ∀ z : ℂ, LocalEquation 6 n z (F z) ∧
      Htwo 6 (F z) (D*(1+‖z‖)^3*Real.exp (T*|z.im|)*diskNorm 7 H)

def SolvesEntire (A : Set Medium) (D T : ℝ) :=
  ∀ n ∈ A, ∀ H : Field, MemLp H 2 (volume.restrict (ball 7)) →
    LocalEquation 7 1 0 H → ∃ F, EntireFamily n H D T F

theorem EntireFamily.slice {n : Medium} {H : Field} {D T : ℝ} {F : ℂ → Field}
    (hf : EntireFamily n H D T F) {k : ℝ} (hk : 0 < k) :
    EntireSlice n k (F k) (D*(1+k)^3*diskNorm 7 H) := by
  obtain ⟨_,_,_,he⟩ := hf
  obtain ⟨hq,hh⟩ := he (k:ℂ)
  refine ⟨?_,hq⟩
  simpa only [Complex.norm_real,Real.norm_of_nonneg hk.le,Complex.ofReal_im,
    abs_zero,mul_zero,Real.exp_zero,mul_one] using hh

#print axioms EntireFamily.slice

end Helmholtz.Direct.Comparison
end
