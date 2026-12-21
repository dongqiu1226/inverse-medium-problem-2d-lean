import WaDualEntire
import WaDiskSquare
import CnLocalGraph

/-! Lemma 3.1, line 612. Implement the bilinear spatial duality using the
Mathlib Riesz isometry composed with pointwise conjugation. The two
conjugate-linear operations give a complex-linear isometric equivalence. -/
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

theorem star_value (u : Ltwo) : ∀ᵐ x : Node, star u x = conj (u x) :=
  Lp.coeFn_star u

theorem star_nonexpansive (u : Ltwo) : ‖star u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [star_value u] with x hx
  rw [hx,Complex.norm_conj]

theorem star_size (u : Ltwo) : ‖star u‖ = ‖u‖ :=
  le_antisymm (star_nonexpansive u) (by simpa only [star_star] using star_nonexpansive (star u))

theorem star_sum (u v : Ltwo) : star (u+v) = star u + star v := by
  apply Lp.ext
  filter_upwards [star_value (u+v),Lp.coeFn_add u v,Lp.coeFn_add (star u) (star v),
    star_value u,star_value v] with x hx he ha hu hv
  rw [hx,he,ha,Pi.add_apply,Pi.add_apply,hu,hv,map_add]

theorem star_scalar (c : ℂ) (u : Ltwo) : star (c • u) = conj c • star u := by
  apply Lp.ext
  filter_upwards [star_value (c • u),Lp.coeFn_smul c u,Lp.coeFn_smul (conj c) (star u),
    star_value u] with x hx he ha hu
  rw [hx,he,ha,Pi.smul_apply,Pi.smul_apply,hu,smul_eq_mul,smul_eq_mul,map_mul]

def bilinear : Ltwo →ₗᵢ[ℂ] (Ltwo →L[ℂ] ℂ) where
  toFun u := toDual ℂ Ltwo (star u)
  map_add' := by
    intro u v
    rw [star_sum,map_add]
  map_smul' := by
    intro c u
    ext1 v
    change inner ℂ (star (c • u)) v = c * inner ℂ (star u) v
    rw [star_scalar,inner_smul_left]
    simp
  norm_map' := by
    intro u
    exact ((toDual ℂ Ltwo).norm_map _).trans (star_size _)

def duality : Ltwo ≃ₗᵢ[ℂ] (Ltwo →L[ℂ] ℂ) :=
  LinearIsometryEquiv.ofSurjective bilinear (by
    intro h
    refine ⟨star ((toDual ℂ Ltwo).symm h),?_⟩
    change toDual ℂ Ltwo (star (star _)) = _
    rw [star_star,LinearIsometryEquiv.apply_symm_apply])

theorem product_pair (u v : Ltwo) :
    Integrable (fun x ↦ u x*v x) ∧ (∫ x, u x*v x) = duality u v := by
  have h : (fun x ↦ u x*v x) =ᵐ[volume] (fun x ↦ inner ℂ (star u x) (v x)) := by
    filter_upwards [star_value u] with x hx
    simp [hx,mul_comm]
  have hi := L2.integrable_inner (𝕜:=ℂ) (star u) v
  refine ⟨hi.congr h.symm,?_⟩
  change _ = inner ℂ (star u) v
  rw [L2.inner_def]
  exact integral_congr_ae h

#print axioms star_value
#print axioms star_nonexpansive
#print axioms star_size
#print axioms star_sum
#print axioms star_scalar
#print axioms product_pair
end Helmholtz.WaveWindow.Control
end
