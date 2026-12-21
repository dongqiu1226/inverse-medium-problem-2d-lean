import HourFProjection
import Helmholtz.P1S6AxisCartesian

/-! The actual local isometry to a round sphere. We use the unit sphere
and the metric multiplied by λ², hence the half-wave time π. The
horizontal coordinate is injective on any interval shorter than 2π/λ. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open P1Strip (rho rho_derivative rho_index)

abbrev Triple := ℝ × ℝ × ℝ

def len2 (v : Triple) := v.1^2 + v.2.1^2 + v.2.2^2

def latitude (y : ℝ) := (Real.cosh y)⁻¹

theorem latitude_pos (y : ℝ) : 0 < latitude y := inv_pos.mpr (Real.cosh_pos _)

theorem meridian (y : ℝ) : rho y ^ 2 + latitude y ^ 2 = 1 := by
  simpa only [P1Strip.index,one_div,← inv_pow,latitude] using rho_index y

theorem latitude_deriv (y : ℝ) : HasDerivAt latitude (-(latitude y * rho y)) y := by
  convert (Real.hasDerivAt_cosh y).inv (Real.cosh_pos _).ne' using 1 <;> try rfl
  unfold latitude P1Strip.rho
  ring

def mercator («λ₀» x y : ℝ) : Triple :=
  (latitude («λ₀»*y) * Real.cos («λ₀»*x), latitude («λ₀»*y) * Real.sin («λ₀»*x), rho («λ₀»*y))

theorem mercator_smooth («λ₀» : ℝ) :
    ContDiff ℝ ∞ (fun z : ℂ => mercator «λ₀» z.re z.im) := by
  have ha : ContDiff ℝ ∞ (fun z : ℂ => «λ₀»*z.re) := contDiff_const.mul Complex.reCLM.contDiff
  have hb : ContDiff ℝ ∞ (fun z : ℂ => «λ₀»*z.im) := contDiff_const.mul Complex.imCLM.contDiff
  have hl : ContDiff ℝ ∞ (fun z : ℂ => latitude («λ₀»*z.im)) :=
    (Real.contDiff_cosh.comp hb).inv (fun _ => (Real.cosh_pos _).ne')
  exact (hl.mul (Real.contDiff_cos.comp ha)).prodMk
    ((hl.mul (Real.contDiff_sin.comp ha)).prodMk (P1Strip.rho_smooth.comp hb))

theorem mercator_unit («λ₀» x y : ℝ) : len2 (mercator «λ₀» x y) = 1 := by
  simp only [len2,mercator,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
  linarith [meridian («λ₀»*y)]

def tangentFrame («λ₀» x y u v : ℝ) : Triple :=
  let a := latitude («λ₀»*y)
  let b := rho («λ₀»*y)
  let c := Real.cos («λ₀»*x)
  let s := Real.sin («λ₀»*x)
  («λ₀»*a*(-s*u-b*c*v),«λ₀»*a*(c*u-b*s*v),«λ₀»*a^2*v)

theorem frame_sq («λ₀» x y u v : ℝ) :
    len2 (tangentFrame «λ₀» x y u v) = «λ₀»^2 * latitude («λ₀»*y)^2 * (u^2+v^2) := by
  let a := latitude («λ₀»*y)
  let b := rho («λ₀»*y)
  let c := Real.cos («λ₀»*x)
  let s := Real.sin («λ₀»*x)
  have h₁ : c^2 + s^2 = 1 := Real.cos_sq_add_sin_sq _
  have h₂ : b^2 + a^2 = 1 := meridian _
  change («λ₀»*a*(-s*u-b*c*v))^2 + («λ₀»*a*(c*u-b*s*v))^2 + («λ₀»*a^2*v)^2 = _
  trans «λ₀»^2*a^2*((c^2+s^2)*(u^2+b^2*v^2)+a^2*v^2)
  · ring
  rw [h₁,one_mul,add_assoc,← add_mul,h₂,one_mul]

theorem mercator_deriv («λ₀» : ℝ) {x y : ℝ → ℝ} {u v t : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => mercator «λ₀» (x s) (y s))
      (tangentFrame «λ₀» (x t) (y t) u v) t := by
  have ha := hx.const_mul «λ₀»
  have hb := hy.const_mul «λ₀»
  have hc := (latitude_deriv («λ₀»*y t)).comp t hb
  have hr := (rho_derivative («λ₀»*y t)).comp t hb
  convert (hc.mul ha.cos).prodMk ((hc.mul ha.sin).prodMk hr) using 1 <;> try rfl
  simp only [tangentFrame,Function.comp_apply,P1Strip.index,one_div,← inv_pow,latitude,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem longitude_unique {a b : ℝ} (h : |a-b| < 2*π)
    (hc : Real.cos a = Real.cos b) (hs : Real.sin a = Real.sin b) : a = b := by
  have he : Real.cos (a-b) = 1 := by
    rw [Real.cos_sub,hc,hs,← pow_two,← pow_two,Real.cos_sq_add_sin_sq]
  obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp he
  have h₁ : -(1:ℝ) < (m:ℝ) := by
    apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
    linarith [(abs_lt.mp h).1]
  have h₂ : (m:ℝ) < 1 := by
    apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
    linarith [(abs_lt.mp h).2]
  have hm' : m = 0 := by
    have : (-1:ℤ) < m := by exact_mod_cast h₁
    have : m < 1 := by exact_mod_cast h₂
    omega
  subst m
  simp at hm
  linarith

theorem mercator_inj {«λ₀» : ℝ} (hscale : 0 < «λ₀») {x y : ℂ}
    (hw : |«λ₀»*x.re-«λ₀»*y.re| < 2*π)
    (he : mercator «λ₀» x.re x.im = mercator «λ₀» y.re y.im) : x = y := by
  simp only [mercator,Prod.mk.injEq] at he
  obtain ⟨ha,hb,hc⟩ := he
  have hl : latitude («λ₀»*x.im) = latitude («λ₀»*y.im) := by
    have he' := meridian («λ₀»*x.im)
    rw [hc] at he'
    exact (sq_eq_sq₀ (latitude_pos _).le (latitude_pos _).le).mp
      (by linarith [meridian («λ₀»*y.im)])
  rw [hl] at ha hb
  apply Complex.ext
  · apply mul_left_cancel₀ hscale.ne'
    exact longitude_unique hw (mul_left_cancel₀ (latitude_pos _).ne' ha)
      (mul_left_cancel₀ (latitude_pos _).ne' hb)
  apply mul_left_cancel₀ hscale.ne'
  apply Real.sinh_injective
  unfold P1Strip.rho at hc
  rw [div_eq_mul_inv,div_eq_mul_inv] at hc
  change Real.sinh _ * latitude («λ₀»*x.im) = Real.sinh _ * latitude («λ₀»*y.im) at hc
  rw [hl] at hc
  exact mul_right_cancel₀ (latitude_pos _).ne' hc

theorem mercator_flip {«λ₀» : ℝ} (hscale : 0 < «λ₀») (x y : ℝ) (rev : Bool) :
    mercator «λ₀» (x + orient rev * (π/«λ₀»)) (-y) = -mercator «λ₀» x y := by
  have hσ : «λ₀» * (x + orient rev * (π/«λ₀»)) = «λ₀»*x + orient rev*π := by
    field_simp <;> ring
  rw [mercator,mercator,hσ,mul_neg]
  cases rev <;> simp [orient,latitude,P1Strip.rho,Real.cos_add,Real.sin_add,
    Real.sinh_neg,Real.cosh_neg,neg_div]

structure IsRound (M : Model ℂ) («λ₀» : ℝ) (D : Set ℂ) (f : ℂ → Triple) : Prop where
  positive : 0 < «λ₀»
  region : IsOpen D
  smooth : ContDiff ℝ ∞ f
  sphere : ∀ z ∈ D, len2 (f z) = 1
  embedding : Set.InjOn f D
  metric : ∀ z ∈ D, ∀ u v : ℝ, ∃ V : Triple,
    HasDerivAt (fun t : ℝ => f (z + t • (⟨u,v⟩ : ℂ))) V 0 ∧
    len2 V = «λ₀»^2*(1+M.r z)*(u^2+v^2)

variable {r p : ℕ} (h : LensData r p)

theorem round_on {D : Set ℂ} (ho : IsOpen D)
    (hp : ∀ z ∈ D, 1 + (medium h).r z = (Real.cosh (frequency r*z.im))⁻¹^2)
    (hw : ∀ x ∈ D, ∀ y ∈ D, |x.re-y.re| < 2*spacing r) :
    IsRound (medium h) (frequency r) D
      (fun z => mercator (frequency r) z.re z.im) := by
  refine ⟨frequency_pos r,ho,mercator_smooth _,fun z _ => mercator_unit _ _ _,?_,?_⟩
  · intro x hx y hy he
    refine mercator_inj (frequency_pos r) ?_ he
    rw [← mul_sub,abs_mul,abs_of_pos (frequency_pos r)]
    have hmm := mul_lt_mul_of_pos_left (hw x hx y hy) (frequency_pos r)
    rw [← half_length r] at hmm
    calc
      _ < _ := hmm
      _ = 2*π := by have := frequency_pos r; field_simp
  intro z hz u v
  let x := fun t : ℝ => z.re+t*u
  let y := fun t : ℝ => z.im+t*v
  have hx : HasDerivAt x u 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add z.re
  have hy : HasDerivAt y v 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add z.im
  refine ⟨tangentFrame (frequency r) z.re z.im u v,?_,?_⟩
  · simpa [x,y,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im] using
      mercator_deriv (frequency r) hx hy
  rw [frame_sq,hp z hz] <;> rfl

theorem round_strip {D : Set ℂ} (ho : IsOpen D)
    (hp : ∀ z ∈ D, plateau h z)
    (hw : ∀ x ∈ D, ∀ y ∈ D, |x.re-y.re| < 2*spacing r) :
    IsRound (medium h) (frequency r) D
      (fun z => mercator (frequency r) z.re z.im) :=
  round_on h ho (fun z hz => profile_disk h (hp z hz)) hw

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
