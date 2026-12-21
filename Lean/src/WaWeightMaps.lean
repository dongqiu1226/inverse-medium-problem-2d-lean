import WaMultiply

/-! Lemma 3.1. Square-root conjugation identifies the physical weighted
spaces with ordinary L². The bounds keep both ellipticity constants explicit. -/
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

def rootWeight (m : Coef) : Field := fun x ↦ (Real.sqrt (m x) : ℂ)

variable {m : Coef} {a B : ℝ}

theorem root_cont (hm : Continuous m) : Continuous (rootWeight m) :=
  Complex.continuous_ofReal.comp hm.sqrt

theorem root_upper (hb : ∀ x, m x ≤ B) (x : Node) :
    ‖rootWeight m x‖ ≤ Real.sqrt B := by
  rw [rootWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hb x)

theorem root_ne (hp : ∀ x, 0 < m x) (x : Node) : rootWeight m x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp x)).ne'

theorem root_sq (hp : ∀ x, 0 < m x) (x : Node) : rootWeight m x^2 = (m x:ℂ) := by
  rw [rootWeight,← Complex.ofReal_pow,Real.sq_sqrt (hp x).le]

theorem root_reciprocal (hm : Continuous m) (hp : ∀ x, 0 < m x) :
    Continuous (fun x ↦ (rootWeight m x)⁻¹) :=
  (root_cont hm).inv₀ (root_ne hp)

theorem reciprocal_upper (ha : 0 < a) (hl : ∀ x, a ≤ m x) (x : Node) :
    ‖(rootWeight m x)⁻¹‖ ≤ (Real.sqrt a)⁻¹ := by
  rw [norm_inv,rootWeight,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [one_div] using
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt (hl x))

def WeightedPair (m : Coef) (a B : ℝ) (P Q : Resolvent) :=
  (∀ u : Ltwo, (∀ᵐ x : Node, P u x = rootWeight m x*u x) ∧
    ‖P u‖ ≤ Real.sqrt B*‖u‖) ∧
  (∀ u : Ltwo, (∀ᵐ x : Node, Q u x = (rootWeight m x)⁻¹*u x) ∧
    ‖Q u‖ ≤ (Real.sqrt a)⁻¹*‖u‖)

theorem weighted_pair (hm : Continuous m) (ha : 0 < a)
    (hl : ∀ x, a ≤ m x) (hb : ∀ x, m x ≤ B) :
    ∃ P Q : Resolvent, WeightedPair m a B P Q := by
  have hp : ∀ x, 0 < m x := fun x ↦ ha.trans_le (hl x)
  have h₁ := root_cont hm
  have h₂ := root_upper hb
  have h₃ := root_reciprocal hm hp
  have h₄ := reciprocal_upper ha hl
  exact ⟨multiply h₁ h₂,multiply h₃ h₄,
    fun u ↦ ⟨multiply_ae h₁ h₂ u,multiply_bound h₁ h₂ u⟩,
    fun u ↦ ⟨multiply_ae h₃ h₄ u,multiply_bound h₃ h₄ u⟩⟩

theorem weighted_inverse {P Q : Resolvent} (h : WeightedPair m a B P Q)
    (hp : ∀ x, 0 < m x) (u : Ltwo) : Q (P u) = u := by
  apply Lp.ext
  filter_upwards [(h.1 u).1,(h.2 (P u)).1] with x hx hy
  rw [hy,hx,inv_mul_cancel_left₀ (root_ne hp x)]

#print axioms root_cont
#print axioms root_upper
#print axioms root_ne
#print axioms root_sq
#print axioms root_reciprocal
#print axioms reciprocal_upper
#print axioms weighted_pair
#print axioms weighted_inverse
end Helmholtz.WaveWindow.Control
end
