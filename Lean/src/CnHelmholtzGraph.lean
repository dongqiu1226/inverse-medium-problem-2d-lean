import CnUniformGraph

/-!
Lemma 3.1, lines 618–620. Place (U,z²nU) in the same closed graph
for every z. Estimate its two components in L² using only a zeroth-order
bound on the coefficient. This is where the exponent three enters.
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

open Helmholtz.WaveWindow.FirstWave.PlanarTests (mult mult_ae mult_bound multField)


variable {n : Medium} {H : Field} {D T B C : ℝ} {U : ℂ → Space}

def coeffMult (hn : Continuous n) (hb : ∀ x, |n x| ≤ B) : Space →L[ℂ] Space :=
  mult hn.measurable hb

theorem coeff_ae (hn : Continuous n) (hb : ∀ x, |n x| ≤ B) (u : Space) (z : ℂ) :
    ∀ᵐ x : Plane, (z^2 • coeffMult hn hb u : Space) x = z^2*(n x:ℂ)*u x := by
  filter_upwards [Lp.coeFn_smul (z^2) (coeffMult hn hb u),
    mult_ae hn.measurable hb u] with x hx hy
  rw [hx,Pi.smul_apply,smul_eq_mul,coeffMult,hy,multField,mul_assoc]

theorem LocalEquation.graph (hn : Continuous n) (hb : ∀ x, |n x| ≤ B)
    {u : Space} {z : ℂ} (h : LocalEquation 7 n z u) :
    (u,z^2 • coeffMult hn hb u) ∈ localGraph 7 := by
  apply localGraph_iff.mpr
  intro φ hφ
  apply (h _ hφ).change
  filter_upwards [coeff_ae hn hb u z] with x hx
  change u x * (-lap φ x-z^2*(n x:ℂ)*φ x) =
    u x * (-lap φ x) - (z^2 • coeffMult hn hb u : Space) x * φ x
  rw [hx]
  ring

def wholeCurve (hn : Continuous n) (hb : ∀ x, |n x| ≤ B) (h : L2Lift n H D T U)
    (z : ℂ) : localGraph 7 :=
  ⟨(U z,z^2 • coeffMult hn hb (U z)),(h.2.2 z).1.graph hn hb⟩

theorem wholeCurve_holo (hn : Continuous n) (hb : ∀ x, |n x| ≤ B)
    (h : L2Lift n H D T U) :
    Differentiable ℂ (wholeCurve hn hb h) :=
  differentiable_in_closed (localGraph_closed 7) (h.pair (coeffMult hn hb))
    (fun z ↦ (h.2.2 z).1.graph hn hb)

def ellipticCost (B C D : ℝ) := C*(1+B)*D

theorem ellipticCost_pos (hB : 0 ≤ B) (hC : 0 < C) (hD : 0 < D) :
    0 < ellipticCost B C D := by unfold ellipticCost; positivity

theorem wholeCurve_bound (hn : Continuous n) (hb : ∀ x, |n x| ≤ B)
    (h : L2Lift n H D T U) (hC : 0 < C) (z : ℂ) :
    C*(‖graphFirst 7 (wholeCurve hn hb h z)‖ + ‖graphSecond 7 (wholeCurve hn hb h z)‖)
      ≤ ellipticCost B C D*(1+‖z‖)^3*Real.exp (T*|z.im|)*diskNorm 7 H := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hq : ‖coeffMult hn hb (U z)‖ ≤ B*‖U z‖ := mult_bound hn.measurable hb _
  have hp : 1+‖z‖^2*B ≤ (1+B)*(1+‖z‖)^2 := by
    nlinarith [norm_nonneg z,sq_nonneg ‖z‖,mul_nonneg hB (norm_nonneg z)]
  change C*(‖U z‖+‖z^2 • coeffMult hn hb (U z)‖) ≤ _
  rw [norm_smul,norm_pow]
  calc
    _ ≤ C*((1+‖z‖^2*B)*‖U z‖) := by
      rw [add_mul,one_mul,mul_assoc (‖z‖^2)]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hq (sq_nonneg _))) hC.le
    _ ≤ C*((1+B)*(1+‖z‖)^2 * (D*(1+‖z‖)*Real.exp (T*|z.im|)*diskNorm 7 H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hp (h.2.2 z).2
        (norm_nonneg _) (by positivity)) hC.le
    _ = _ := by unfold ellipticCost; ring

#print axioms coeff_ae
#print axioms LocalEquation.graph
#print axioms wholeCurve_holo
#print axioms ellipticCost_pos
#print axioms wholeCurve_bound

end Helmholtz.Direct.Comparison
end
