import RayGeometric
import Helmholtz.P1S5Riesz
import Helmholtz.P1S5Multiplier

/-!
Class C, Lemma 5.5, source/main.tex 1635–1663.
Recover the factor 2 and the exact Fourier main term from the polar
and Santaló formulas. The signed error here is a specified kernel,
not an unidentified scalar remainder.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Riesz Helmholtz.P1S5Symbol MeasureTheory Set Metric
set_option maxHeartbeats 1000000

def principal (n : Medium) (x y : Plane) :=
  2 * (fourth n x)⁻¹ * (fourth n y)⁻¹ * ‖x-y‖⁻¹

def residual (n : Medium) (j : Kernel) (x y : Plane) := normal j x y - principal n x y

theorem physical_disk {w : Contrast} (hw : Supported w) :
    Integrable (physical w) square ∧
      (∫ p, physical w p ∂square) = ∫ ξ, riesz w ξ := by
  unfold square area
  rw [Measure.prod_restrict]
  refine ⟨(physical_int hw).restrict,?_⟩
  rw [← riesz_pair hw]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw,
    Measure.quasiMeasurePreserving_snd.ae hw] with p hx hy
  intro hp
  have hn : 1 ≤ ‖p.1‖ ∨ 1 ≤ ‖p.2‖ := by
    by_contra! h
    exact hp ⟨mem_ball_zero_iff.mpr h.1,mem_ball_zero_iff.mpr h.2⟩
  rcases hn with h|h
  · simp [physical,hx h]
  simp [physical,hy h]

theorem principal_form {n : Medium} {v w : Contrast} (hv : Supported v)
    (hw : ∀ᵐ x ∂(volume : Measure Plane), w x = (fourth n x)⁻¹ * v x) :
    Integrable (score (principal n) v) square ∧
      form (principal n) v = 2 * ∫ ξ, riesz w ξ := by
  have hs : Supported w := by
    filter_upwards [hv,hw] with x hx he
    intro h
    rw [he,hx h,mul_zero]
  have he : score (principal n) v =ᵐ[square] fun p => 2 * physical w p := by
    have h : ∀ᵐ x ∂area, w x = (fourth n x)⁻¹ * v x := ae_restrict_of_ae hw
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with p hx hy
    rw [score,principal,physical,hx,hy]
    ring
  obtain ⟨hi,hp⟩ := physical_disk hs
  have hi' := (hi.const_mul 2).congr he.symm
  refine ⟨hi',?_⟩
  rw [← score_integral hi',integral_congr_ae he,integral_const_mul,hp]

theorem residual_form {n : Medium} {j : Kernel} {v w : Contrast} (hv : Supported v)
    (hw : ∀ᵐ x ∂(volume : Measure Plane), w x = (fourth n x)⁻¹ * v x)
    {B : ℝ} (hk : Schur (normal j) B) :
    form (normal j) v = 2 * (∫ ξ, riesz w ξ) + form (residual n j) v := by
  obtain ⟨hi,hp⟩ := principal_form hv hw
  have hj := (schur_form hk v).1
  have he : score (residual n j) v = fun p => score (normal j) v p - score (principal n) v p := by
    funext p
    unfold score residual
    ring
  have hr : Integrable (score (residual n j) v) square := by rw [he]; exact hj.sub hi
  rw [← score_integral hr,he,integral_sub hj hi,score_integral hi,score_integral hj,hp]
  ring

theorem normal_identity {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) {Q : Entry} {P : Center}
    (hq : PullbackNull b Q) (hp : Through n τ Q P) (hs : Santalo n b u τ Q)
    {j : Kernel} (hl : PolarLaw n u τ Q P j)
    (hm : Measurable (Function.uncurry j)) {B : ℝ} (hk : Schur (normal j) B)
    {v w : Contrast} (hv : Supported v)
    (hw : ∀ᵐ x ∂(volume : Measure Plane), w x = (fourth n x)⁻¹ * v x) :
    ‖J n v‖^2 = 2 * (∫ ξ, riesz w ξ) + form (residual n j) v := by
  rw [← real_inner_self_eq_norm_sq,geometric_pair hn hrep hq hp hs hl hm hk hv hv]
  exact residual_form hv hw hk

#print axioms physical_disk
#print axioms principal_form
#print axioms residual_form
#print axioms normal_identity
end Helmholtz.Interfaces.RayForms
end
