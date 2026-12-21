import P1S5RayExpansion
import Helmholtz.P1S5InteriorCut
import Helmholtz.P1S5Polarized

/-!
Class C. Lemma 5.5, source/main.tex 1635–1678.
The optical expansion is read with the test position first. This
is the correct orientation for the transposed normal kernel.
Recover its left-weighted residual and prove the bilinear formula.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness Helmholtz.P1S5Polar
open Helmholtz.P1S5Kernel Helmholtz.P1S5Gain
open Helmholtz.P1S5Symbol (fourth)
open Set MeasureTheory Filter Metric
set_option maxHeartbeats 1300000

variable {r s c B C R : ℝ} {n : Medium} {j : Kernel} {A : Matrix}

def InteriorExpansion (n : Medium) (j : Kernel) (r s c B : ℝ) : Prop :=
  ∃ g : Coeffs, g.OnDisk s c B ∧ ∀ x ∈ ball (0:Plane) r, ∀ y ∈ D, x ≠ y →
    j y x = radius (x,y) * g.D (coords (x,y)) * g.J (coords (x,y)) ∧
    (fourth n x)⁻¹ * (fourth n y)⁻¹ = g.W (coords (x,y))

def ResidualIdentity (n : Medium) (j : Kernel) (r : ℝ) (A : Matrix) : Prop :=
  ∀ x ∈ ball (0:Plane) r, ∀ y ∈ D, x ≠ y →
    A x y = -(fourth n x)/2 * (normal j y x - principal n x y)

theorem InteriorExpansion.restrict (hg : InteriorExpansion n j r s c B) (hr : 1 < r)
    (hsym : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → j x y = j y x) : Expansion n j s c B := by
  obtain ⟨g,hg,he⟩ := hg
  refine ⟨g,hg,?_⟩
  intro x hx y hy hxy
  rw [hsym x hx y hy hxy]
  exact he x (ball_subset_ball hr.le hx) y hy hxy

theorem dual_kernel (hn : ContDiff ℝ 4 n.n) (hr : 1 < r) (hs : r < s)
    (hc : 0 < c) (he : InteriorExpansion n j r s c B) :
    ∃ (C : ℝ) (A : Matrix), Regular C (2*s) A ∧ Estimates C (Function.uncurry A) ∧
      ResidualIdentity n j r A := by
  obtain ⟨g,hg,he⟩ := he
  obtain ⟨C,hC,hu⟩ := side_regular hr hs hn hc hg
  refine ⟨C,_,hC,hu,?_⟩
  intro x hx y hy hxy
  have hx' : ‖x‖ ≤ r := (mem_ball_zero_iff.mp hx).le
  have hy' : ‖y‖ ≤ r := (mem_ball_zero_iff.mp hy).le.trans hr.le
  have ht := hg (x,y) hxy (hx'.trans hs.le) (hy'.trans hs.le)
  have hm := Coeffs.cancel ht hc (radius_pos (p:=(x,y)) hxy).ne'
  obtain ⟨hj,hw⟩ := he x hx y hy hxy
  change radius (x,y) * sideKernel hr hs n g (coords (x,y)) = _
  rw [sideKernel,side_one hr hs n (p:=(x,y)) hxy hx' hy',mul_left_comm,
    normal,principal,hj,mul_assoc 2 _ (fourth n y)⁻¹,hw,norm_sub_rev]
  exact congrArg (fun t => -(fourth n x)/2*t) hm.symm

theorem test_inside (i : Test r) : Inside r i.val := by
  obtain ⟨f,_,_,hs,he⟩ := i.property
  filter_upwards [he] with x hx
  intro h
  rw [hx]
  by_contra hu
  exact (not_lt.mpr h) (mem_ball_zero_iff.mp (hs (subset_tsupport f hu)))

theorem weighted_eq {v w : Contrast} (hv : Supported v) (hw : Scaled n v w)
    (i : Test r) {g : Contrast} (hg : Scaled n i.val g) (he : ResidualIdentity n j r A) :
    mixed (Function.swap (normal j)) i.val v =ᵐ[volume.prod volume]
      fun p => 2 * (direct g w p - mixed A g v p) := by
  filter_upwards [P1S5Riesz.off_diag,Measure.quasiMeasurePreserving_fst.ae hg,
    Measure.quasiMeasurePreserving_snd.ae hw,Measure.quasiMeasurePreserving_snd.ae hv,
    Measure.quasiMeasurePreserving_fst.ae (test_inside i)] with p hp hx hy ht hi
  rcases lt_or_ge ‖p.1‖ r with h|h
  · rcases lt_or_ge ‖p.2‖ 1 with h'|h'
    · rw [mixed,mixed,direct,hx,hy,he _ (mem_ball_zero_iff.mpr h)
        _ (mem_ball_zero_iff.mpr h') (sub_ne_zero.mp hp),Function.swap,principal]
      have hn := (fourth_pos n p.1).ne'
      field_simp
      ring
    simp [mixed,direct,ht h',hy]
  simp [mixed,direct,hi h,hx]

theorem weighted_pair (hr : 1 < r) (ha : Regular C R A) (he : ResidualIdentity n j r A)
    {v w : Contrast} {U : State} (hv : Supported v) (hw : Scaled n v w) (hu : Spectral w U)
    (i : Test r) {g : Contrast} {H : State} (hg : Scaled n i.val g) (hh : Spectral g H) :
    Integrable (mixed (Function.swap (normal j)) i.val v) (volume.prod volume) ∧
    (∫ p, mixed (Function.swap (normal j)) i.val v p ∂(volume.prod volume)) =
      2 * (inner ℝ U H - inner ℝ (ha.bound.act v) g) := by
  have hg' : Inside r g := by
    filter_upwards [hg,test_inside i] with x hx hy
    intro h
    rw [hx,hy h,mul_zero]
  have hw' := Inside.mono (show Inside 1 w from hw.support hv) hr.le
  have h₁ := direct_int hg' hw'
  have h₂ := ha.bound.mixed_int g v
  have h := weighted_eq hv hw i hg he
  refine ⟨((h₁.sub h₂).const_mul 2).congr h.symm,?_⟩
  rw [integral_congr_ae h,integral_const_mul,integral_sub h₁ h₂,
    direct_pair hg' hw' hh hu,← ha.bound.pair,real_inner_comm H U,real_inner_comm g]

#print axioms InteriorExpansion.restrict
#print axioms dual_kernel
#print axioms test_inside
#print axioms weighted_eq
#print axioms weighted_pair
end Helmholtz.Interfaces.RayForms
end
