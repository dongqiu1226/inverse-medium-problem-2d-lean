import WaLiftFloor

/-! Lemma 2.2. Surface normalization in two dimensions. The factor two in
the trace is essential for the Morawetz boundary term. -/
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

theorem unit_basis (i : Fin 2) : ‖basisVec i‖ = 1 := by
  have h : ‖basisVec i‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,pair_formula]
    fin_cases i <;> norm_num [basisVec]
  nlinarith [norm_nonneg (basisVec i)]

theorem radial_weight {m f : Coef} {b : ℝ} (hb : 3 < b)
    (hf : ContDiff ℝ ∞ f) (hzero : EventuallyZero f b)
    (hm : flatOutside m (3/2)) (c L : ℝ) :
    RadialTrace (reinforce f L)
      (weight m (reinforce f L) (floorField b c L)) (b+1) L := by
  intro x hx
  have h := wing_outer (by linarith : 3 ≤ ‖x‖)
  obtain ⟨hd,hd'⟩ := vanish_jet hzero (by linarith : b < ‖x‖)
  constructor
  · intro v
    rw [reinforce_deriv hf,hd,ContinuousLinearMap.zero_apply,zero_add,(h v).1]
  · have he : ∀ i : Fin 2, fderiv ℝ (fderiv ℝ (reinforce f L)) x (basisVec i) (basisVec i) = L := by
      intro i
      rw [reinforce_hess hf,hd',ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply,
        (h (basisVec i)).2,unit_basis]
      ring
    have ht : traceHess (reinforce f L) x = 2*L := by
      unfold traceHess
      rw [Fin.sum_univ_two,he,he]
      ring
    unfold weight
    rw [ht,hm x (by linarith),floor_outer hb hx]
    ring

#print axioms unit_basis
#print axioms radial_weight
end Helmholtz.WaveWindow.Control
end
