import HourGPS
import HourDCuts
import PlaneJump

/- The plane-wave Gram kernel in §6 and the coefficients in §5 use
different definitions of J. Identify the two precisely, including the
Fourier coefficient at order zero. The outgoing extension can have
any value at the origin. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.HourD Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk (bessel)
open Helmholtz.Instability.FirstBorn.Kernels (zeroth_incidence bessel_real)
namespace Helmholtz.Instability.P1HS.Cone.Source
open P1Flow

theorem zeroth_eq {s : ℝ} (hs : 0 ≤ s) : Bessel.J 0 s = bessel 0 s := by
  have h := Bessel.jacobi_anger 0 s 0
  simp only [Int.cast_zero,zero_mul,Complex.exp_zero,mul_one,zpow_zero,one_mul,sub_zero] at h
  have he : Helmholtz.Optimality.AngularParity.incident s 1 0 =
      ∫ t in (0:ℝ)..2*π, Complex.exp (((s*Real.cos t:ℝ):ℂ)*Complex.I) := by
    unfold Helmholtz.Optimality.AngularParity.incident
    apply intervalIntegral.integral_congr
    intro t _
    simp [Helmholtz.Optimality.AngularParity.oscillation,ray_eq,turn]
  rw [← h,← he,zeroth_incidence hs,norm_one,mul_one]
  push_cast
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (by positivity : (2:ℝ)*π ≠ 0))

def fill (B : ℂ → ℂ) (z : ℂ) :=
  if z = 0 then Complex.I / 4 * Bessel.J 0 0 else B z

variable {B : ℂ → ℂ} {H : Radial.Profile}

theorem fill_of_re {z : ℂ} (hz : 0 < z.re) : fill B z = B z :=
  if_neg (fun h => by simp [h] at hz)

theorem outgoing_fill (h : Hankel.Outgoing B) : Hankel.Outgoing (fill B) := by
  constructor
  · intro z hz
    apply (h.analytic z hz).congr
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz]
      with w hw using (fill_of_re hw).symm
  obtain ⟨R,C,hc⟩ := h.tail
  refine ⟨R,C,fun z hz hr => ?_⟩
  simpa only [Hankel.reduced,fill_of_re hz] using hc z hz hr

theorem fill_same (h : SameHankel B H) : SameHankel (fill B) H := by
  intro s hs
  exact (fill_of_re (by simpa using hs : 0 < (s:ℂ).re)).trans (h s hs)

theorem normal_fill (h : SameHankel B H) (hj : BesselNormalization H) :
    Normalized (fill B) := by
  intro s hs
  rw [zeroth_eq hs,← bessel_real]
  rcases hs.eq_or_lt with hz|hp
  · subst s
    simp only [fill,Complex.ofReal_zero,if_pos rfl,zeroth_eq le_rfl]
    conv_lhs => rw [← bessel_real 0 0]
    conv_rhs => lhs; rw [← bessel_real 0 0]
    simp
  rw [fill_same h s hp,← hj s hp]
  apply Complex.ext <;> simp <;> ring

end Helmholtz.Instability.P1HS.Cone.Source
end
