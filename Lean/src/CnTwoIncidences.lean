import CnReciprocal

/-!
Equation (identity). Establish the two-coefficient integral formula and then
its single-coefficient special case. The latter exchanges the incoming and
testing directions, which differ before applying reciprocity.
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

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)


def pairField (n m : Medium) (u v : Field) (x : Plane) :=
  ((n x:ℂ)-(m x:ℂ))*u x*v x

def pair (n m : Medium) (u v : Field) :=
  ∫ x, pairField n m u v x ∂unitDisk

def volumeMoment (n : Medium) (k : ℝ) (u : Field) (α : ℝ) :=
  ∫ x, defect n k u x*inc k α x ∂unitDisk

variable {H : Profile} {k α β : ℝ} {n m : Medium} {u v : Field}

theorem pair_continuous (hn : Continuous n) (hm : Continuous m)
    (hu : Continuous u) (hv : Continuous v) : Continuous (pairField n m u v) :=
  (((Complex.continuous_ofReal.comp hn).sub
    (Complex.continuous_ofReal.comp hm)).mul hu).mul hv

theorem pair_self (n : Medium) (u v : Field) : pair n n u v = 0 := by
  simp [pair,pairField]

theorem scattered_pair (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hk : 0 < k) (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : OutgoingSolution n k β u) (hv : OutgoingSolution m k α v) :
    (∫ x, defect n k u x*(v-inc k α) x ∂unitDisk) =
      ∫ x, defect m k v x*(u-inc k β) x ∂unitDisk := by
  rw [hl m hm k hk α v hv,hl n hn k hk β u hu]
  exact green_reciprocity h d hk
    (defect_continuous hn.1.continuous _ hu.1.1.continuous)
    (defect_continuous hm.1.continuous _ hv.1.1.continuous)
    (defect_unit hn k u) (defect_unit hm k v)

theorem split_moment (k α : ℝ) (hn : OriginalMedium n)
    (hu : Continuous u) (hv : Continuous v) :
    (∫ x, defect n k u x*(v-inc k α) x ∂unitDisk) =
      (∫ x, defect n k u x*v x ∂unitDisk) - volumeMoment n k u α := by
  have hd := defect_continuous hn.1.continuous k hu
  simp only [Pi.sub_apply,mul_sub]
  exact integral_sub (spatial_integrable (hd.mul hv))
    (spatial_integrable (hd.mul (incident_smooth k α).continuous))

theorem cross_incidences (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hk : 0 < k) (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : OutgoingSolution n k β u) (hv : OutgoingSolution m k α v) :
    (k:ℂ)^2 * pair n m u v = volumeMoment n k u α-volumeMoment m k v β := by
  have hc := hu.1.1.continuous
  have hd := hv.1.1.continuous
  have hh := scattered_pair h d hl hk hn hm hu hv
  rw [split_moment k α hn hc hd,split_moment k β hm hd hc] at hh
  have he : volumeMoment n k u α-volumeMoment m k v β =
      (∫ x, defect n k u x*v x ∂unitDisk)-(∫ x, defect m k v x*u x ∂unitDisk) := by
    linear_combination -hh
  rw [he,← integral_sub (f := fun x ↦ defect n k u x * v x) (g := fun x ↦ defect m k v x * u x) (spatial_integrable
    ((defect_continuous hn.1.continuous k hc).mul hd)) (spatial_integrable
    ((defect_continuous hm.1.continuous k hd).mul hc)),pair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold defect pairField
  ring

theorem same_incidences (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hk : 0 < k) (hn : OriginalMedium n)
    (hu : OutgoingSolution n k β u) (hv : OutgoingSolution n k α v) :
    volumeMoment n k u α = volumeMoment n k v β := by
  have he := cross_incidences h d hl hk hn hn hu hv
  rw [pair_self,mul_zero] at he
  exact sub_eq_zero.mp he.symm

#print axioms pair_continuous
#print axioms pair_self
#print axioms scattered_pair
#print axioms split_moment
#print axioms cross_incidences
#print axioms same_incidences

end Helmholtz.Direct.Comparison
end
