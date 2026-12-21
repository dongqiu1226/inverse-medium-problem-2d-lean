import WaHarmonicData
import CnSmoothGraph

/-! Lemma 3.1. Translate the two dual equations to and from the actual weak
spatial equation. The represented fields are paired bilinearly. -/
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

variable {H : Field} {m : Coef} {P Q : Resolvent} {a B : ℝ}

theorem harmonic_orthogonal (hw : WeightedPair m a B P Q)
    (hm : OriginalMedium m) (h : MemLp H 2 (volume.restrict (ball 7)))
    (he : LocalEquation 7 1 0 H) :
    ∀ u p, SmoothGraph m u p → duality (P (dataSpace h)) p = 0 := by
  rintro u p ⟨φ,hφ,_,hp⟩
  rw [← (product_pair (P (dataSpace h)) p).2,← data_harmonic h he hφ]
  apply integral_congr_ae
  filter_upwards [(hw.1 (dataSpace h)).1,hp] with x hx hx'
  rw [hx,hx']
  change (rootWeight m x * dataSpace h x) * ((rootWeight m x)⁻¹ * -lap φ x) = _
  have hn := root_ne hm.2.1 x
  field_simp <;> ring

theorem root_residual (hp : ∀ x, 0 < m x) (x : Node) (z r b v : ℂ) :
    (rootWeight m x)⁻¹*r*(-b-z^2*(m x:ℂ)*v) =
      r*((rootWeight m x)⁻¹*(-b)-z^2*(rootWeight m x*v)) := by
  rw [← root_sq hp x]
  have hn := root_ne hp x
  field_simp

theorem graph_to_equation (hw : WeightedPair m a B P Q) (hm : OriginalMedium m)
    (z : ℂ) (r : Ltwo →L[ℂ] ℂ)
    (hr : ∀ u p, SmoothGraph m u p → r (p-z^2 • u) = 0) :
    LocalEquation 7 m z (Q (duality.symm r)) := by
  intro φ hφ
  obtain ⟨u,p,hu,hp,hg⟩ := smooth_graph hm hφ
  let w := duality.symm r
  have he : (fun x ↦ Q w x*(-lap φ x-z^2*(m x:ℂ)*φ x)) =ᵐ[volume]
      (fun x ↦ w x*(p-z^2 • u) x) := by
    filter_upwards [hu,hp,(hw.2 w).1,Lp.coeFn_sub p (z^2 • u),Lp.coeFn_smul (z^2) u]
      with x hx hy ha hb hc
    rw [ha,hb,Pi.sub_apply,hc,Pi.smul_apply,smul_eq_mul,hx,hy]
    exact root_residual hm.2.1 x z (w x) (lap φ x) (φ x)
  obtain ⟨hi,ht⟩ := product_pair w (p-z^2 • u)
  refine ⟨hi.congr he.symm,?_⟩
  rw [integral_congr_ae he,ht]
  change duality (duality.symm r) _ = 0
  rw [LinearIsometryEquiv.apply_symm_apply,hr u p hg]

#print axioms harmonic_orthogonal
#print axioms root_residual
#print axioms graph_to_equation
end Helmholtz.WaveWindow.Control
end
