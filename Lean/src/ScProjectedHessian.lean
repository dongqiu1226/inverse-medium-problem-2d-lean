import ScInsideSegment

/-!
Lines 415–420 and 1221–1227. Positive m f δ gives an
Euclidean lower bound δ along the trajectory. The optical
constant is δ/C for m ≤ C. The two first variations cancel
before any lower bound is taken.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


theorem one_sided_taylor {a b c : ℝ} (hab : a ≤ b)
    {f v w : ℝ → ℝ} (h1 : ∀ t ∈ Icc a b, HasDerivAt f (v t) t)
    (h2 : ∀ t ∈ Icc a b, HasDerivAt v (w t) t)
    (hl : ∀ t ∈ Icc a b, c ≤ w t) :
    f a + v a * (b-a) + c*(b-a)^2/2 ≤ f b := by
  have hv (t : ℝ) (ht : t ∈ Icc a b) : v a + c*(t-a) ≤ v t := by
    have hd (u : ℝ) (hu : u ∈ Icc a t) :
        HasDerivAt (fun s ↦ v s - c*s) (w u-c) u := by
      simpa only [mul_one] using! (h2 u ⟨hu.1,hu.2.trans ht.2⟩).sub
        ((hasDerivAt_id' u).const_mul c)
    have step := increase_of_derivative ht.1 hd
      (fun u hu ↦ sub_nonneg.mpr (hl u ⟨hu.1,hu.2.trans ht.2⟩))
    change v a-c*a ≤ v t-c*t at step
    linarith
  have hd (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivAt (fun s ↦ f s - v a*s - c*(s-a)^2/2)
        (v u - v a - c*(u-a)) u := by
    convert ((h1 u hu).sub ((hasDerivAt_id' u).const_mul (v a))).sub
      (((((hasDerivAt_id' u).sub_const a).pow 2).const_mul c).div_const 2) using 1 <;> try rfl
    ring
  have step := increase_of_derivative hab hd (fun u hu ↦ by linarith only [hv u hu])
  change f a - v a*a - c*(a-a)^2/2 ≤ f b - v a*b - c*(b-a)^2/2 at step
  linarith

theorem average_taylor {t c : ℝ} (ht : 0 ≤ t)
    {f v w : ℝ → ℝ} (h1 : ∀ u ∈ Icc (-t) t, HasDerivAt f (v u) u)
    (h2 : ∀ u ∈ Icc (-t) t, HasDerivAt v (w u) u)
    (hl : ∀ u ∈ Icc (-t) t, c ≤ w u) :
    2*f 0 + c*t^2 ≤ f (-t) + f t := by
  have hp (u : ℝ) (hu : u ∈ Icc 0 t) : u ∈ Icc (-t) t :=
    ⟨(neg_nonpos.mpr ht).trans hu.1,hu.2⟩
  have hm (u : ℝ) (hu : u ∈ Icc 0 t) : -u ∈ Icc (-t) t :=
    ⟨neg_le_neg hu.2,(neg_nonpos.mpr hu.1).trans ht⟩
  have hn (u : ℝ) : HasDerivAt (fun r : ℝ ↦ -r) (-1) u := (hasDerivAt_id' u).neg
  have h1' (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt (fun r ↦ f (-r)) (-v (-u)) u := by
    simpa only [Function.comp_def,neg_smul,one_smul] using
      (h1 _ (hm u hu)).scomp u (hn u)
  have h2' (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt (fun r ↦ -v (-r)) (w (-u)) u := by
    simpa only [Function.comp_def,neg_smul,one_smul,neg_neg] using!
      ((h2 _ (hm u hu)).scomp u (hn u)).neg
  have r := one_sided_taylor ht (fun u hu ↦ h1 _ (hp u hu))
    (fun u hu ↦ h2 _ (hp u hu)) (fun u hu ↦ hl _ (hp u hu))
  have l := one_sided_taylor ht (v := fun u ↦ -v (-u)) (w := fun u ↦ w (-u))
    h1' h2' (fun u hu ↦ hl _ (hm u hu))
  simp only [neg_zero,sub_zero] at l r
  linarith only [l,r]


variable {m f : Fn} {X P : ℝ → Plane} {C E δ τ t : ℝ}

theorem projected_acceleration (hd : Differentiable ℝ m) (hm : ∀ x, 0 < m x)
    (ho : solves m X P) (u : ℝ) :
    HasDerivAt (velocity m X P)
      ((‖velocity m X P u‖^2/2) • force m (X u) -
       (fderiv ℝ m (X u) (velocity m X P u) / m (X u)) • velocity m X P u) u := by
  obtain ⟨hx,z,hz,hv⟩ := ho u
  have hf : z = (‖P u‖^2 / m (X u)) • force m (X u) := by
    apply same_vector
    intro v
    rw [show inner ℝ z v = inner ℝ v z from real_inner_comm _ _,
      show inner ℝ ((‖P u‖^2 / m (X u)) • force m (X u)) v =
        inner ℝ v ((‖P u‖^2 / m (X u)) • force m (X u)) from real_inner_comm _ _,
      real_inner_smul_right,hv,force_inner]
    field_simp [(hm (X u)).ne'] <;> ring
  rw [hf] at hz
  let b := fderiv ℝ m (X u) (velocity m X P u)
  have hd' : HasDerivAt (fun s ↦ m (X s)) b u :=
    (hd (X u)).hasFDerivAt.comp_hasDerivAt u hx
  have hc := ((hasDerivAt_const u (2:ℝ)).div hd' (hm (X u)).ne').smul hz
  have hcoef : (0*m (X u)-2*b)/(m (X u))^2 = -(b / m (X u))*(2/m (X u)) := by
    field_simp [(hm (X u)).ne'] <;> ring
  have hs : ‖velocity m X P u‖^2/2 = (2/m (X u)) * (‖P u‖^2/m (X u)) := by
    rw [Helmholtz.Nontrapping.EscapeGraph.velocity,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    field_simp [(hm (X u)).ne'] <;> ring
  rw [hs,mul_smul]
  rw [hcoef,mul_smul,neg_smul] at hc
  convert hc using 1 <;> rfl

theorem projected_hessian (hd : Differentiable ℝ m) (hm : ∀ x, 0 < m x)
    (ho : solves m X P) {u : ℝ} (hv : Positive m f δ (X u)) :
    HasDerivAt (fun s ↦ fderiv ℝ f (X s) (velocity m X P s))
      (metricHessian m f (X u) (velocity m X P u)) u := by
  have h := (hv.1.second.hasFDerivAt.comp_hasDerivAt u (ho u).1).clm_apply
    (projected_acceleration hd hm ho u)
  convert h using 1 <;> try rfl
  simp only [metricHessian,Function.comp_def,map_sub,map_smul,smul_eq_mul,Helmholtz.Nontrapping.EscapeGraph.velocity]
  ring

theorem two_ended_gain (hd : Differentiable ℝ m) (hb : Bounds m C)
    (ho : solves m X P) (he : energy m X P 0 = E) (hp : 0 < E)
    (hδ : 0 < δ) (ht : 0 ≤ t)
    (hf : ∀ u ∈ Icc (-t) t, Positive m f δ (X u)) :
    2*f (X 0) + 4*(δ/C)*E*t^2 ≤ f (X (-t)) + f (X t) := by
  let v := fun u ↦ fderiv ℝ f (X u) (velocity m X P u)
  let w := fun u ↦ metricHessian m f (X u) (velocity m X P u)
  apply average_taylor (f := fun u ↦ f (X u)) (v := v) (w := w) ht
  · intro u hu
    exact (hf u hu).1.first.hasFDerivAt.comp_hasDerivAt u (ho u).1
  · exact fun u hu ↦ projected_hessian hd hb.pos ho (hf u hu)
  intro u hu
  refine le_trans ?_ ((hf u hu).2 (velocity m X P u))
  rw [Helmholtz.Nontrapping.EscapeGraph.velocity,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mass_anywhere hd hb.pos ho he]
  have hm := hb.pos (X u)
  calc
    _ = δ*(4*E/C) := by ring
    _ ≤ δ*(4*E/m (X u)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) hm (hb.upper _)) hδ.le
    _ = _ := by field_simp [hm.ne'] <;> ring

#print axioms one_sided_taylor
#print axioms average_taylor
#print axioms projected_acceleration
#print axioms projected_hessian
#print axioms two_ended_gain

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
