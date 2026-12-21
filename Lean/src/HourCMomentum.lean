import HourCSupport
import HourCPropagation

/-!
Right momentum cutoff on the genuine admissible set. Explicit open
margins separate the pass region from the support of every derivative
of the cutoff. This leaves a full neighbourhood of the characteristic
input untouched.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol
open Helmholtz.Instability.Strip
open RigidStrip (medium Margin momCap posCap)

def notch (c : ℝ) (hc : 0 < c) : ContDiffBump (0:ℝ) :=
  ⟨5*c/8,3*c/4,by positivity,by linarith⟩

variable {c : ℝ} (hc : 0 < c)

def gate (ζ : ℂ) := momCap ζ * (1 - notch c hc ζ.im)

theorem gate_smooth : ContDiff ℝ ∞ (gate hc) :=
  momCap.contDiff.mul (contDiff_const.sub
    ((notch c hc).contDiff.comp Complex.imCLM.contDiff))

theorem gate_one {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (he : c ≤ |ζ.im|) :
    ∀ᶠ w₀ in 𝓝 ζ, gate hc w₀ = 1 := by
  have h : Continuous (fun w₀ : ℂ => |w₀.im|) := Complex.continuous_im.abs
  filter_upwards [continuous_norm.continuousAt.eventually
    (Iio_mem_nhds (show ‖ζ‖ < 3/2 by linarith)),
    h.continuousAt.eventually (Ioi_mem_nhds (show 3*c/4 < |ζ.im| by linarith))] with w₀ h₁ h₂
  rw [gate,momCap.one_of_mem_closedBall
    (by rw [Metric.mem_closedBall,dist_zero_right]; exact le_of_lt h₁),
    (notch c hc).zero_of_le_dist (by rw [dist_zero_right,Real.norm_eq_abs]; exact le_of_lt h₂),
    sub_zero,one_mul]

theorem gate_dead {ζ : ℂ} (hζ : ζ.im ∉ zone c 3) : ∀ᶠ w₀ in 𝓝 ζ, gate hc w₀ = 0 := by
  by_cases h : c/2 < |ζ.im|
  · have hu : 3 ≤ |ζ.im| := le_of_not_gt (fun hh => hζ ⟨h,hh⟩)
    have hn := hu.trans (Complex.abs_im_le_norm ζ)
    filter_upwards [continuous_norm.continuousAt.eventually
      (Ioi_mem_nhds (show 2 < ‖ζ‖ by linarith))] with w₀ hw₀
    rw [gate,momCap.zero_of_le_dist (by rw [dist_zero_right];exact le_of_lt hw₀),zero_mul]
  have h₀ : Continuous (fun w₀ : ℂ => |w₀.im|) := Complex.continuous_im.abs
  filter_upwards [h₀.continuousAt.eventually
    (Iio_mem_nhds (show |ζ.im| < 5*c/8 by linarith))] with w₀ hw₀
  rw [gate,(notch c hc).one_of_mem_closedBall
    (by rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs];exact le_of_lt hw₀),
    sub_self,mul_zero]

theorem gate_support (ζ : ℂ) (h : 2 ≤ ‖ζ‖) : gate hc ζ = 0 := by
  rw [gate,momCap.zero_of_le_dist (by rw [dist_zero_right]; exact h),zero_mul]

variable {r p J l : ℕ} {h : LensData r p} {δ : ℝ} {A : Op ℂ LocalOp}
  {v : Window J → X}

theorem full_on_input (d : Margin h δ) (hv : Admissible h δ A l v)
    (t : Track J) (x : ℂ × ℂ) (hx : x ∈ WF A t.h (fun i => v (t.pt i)))
    (hd : x.1 ∈ tsupport (medium h).χ) :
    ∀ᶠ y in 𝓝 x, posCap y.1 * gate (Real.sqrt_pos.mpr d.pos) y.2 = 1 := by
  have hn := ((disk_margin h).1.inside _ hd).1
  have hs : ‖x.2‖ ≤ 1 := by
    have hc := (hv.2 t x hx hd).1
    unfold Model.Char at hc
    nlinarith [((disk_margin h).1.range x.1).2]
  filter_upwards [(continuous_fst.norm.continuousAt.eventually
    (Iio_mem_nhds (show ‖x.1‖ < 3/4 by linarith))),
    continuous_snd.continuousAt.eventually
      (gate_one (Real.sqrt_pos.mpr d.pos) hs (hv.separation d t x hx hd).1)] with y hy he
  rw [posCap.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right];exact le_of_lt hy),
    one_mul]
  exact he

variable {D : Set ℂ}

def carrier (s : ℝ) (z ζ : ℂ) :=
  Complex.exp (((inner ℝ z ζ / s:ℝ):ℂ)*Complex.I)

def amplitude (s : ℝ) (u : localRows D c 3) (x : ℂ × ℂ) :=
  (gate hc x.2:ℂ)*carrier s x.1 x.2*RealWindow.Symbol.value u x.1 x.2

theorem base_smooth : ContDiff ℝ ∞ (fun x : ℂ × ℂ => baseAt x.1 x.2.re) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [baseAt]
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd

theorem amplitude_smooth (s : ℝ) (u : localRows D c 3) :
    ContDiff ℝ ∞ (amplitude hc s u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x.2.im ∈ zone c 3
  · have H := (u.property.2 [] (baseAt x.1 x.2.re) x.2.im hx).comp x
      (base_smooth.prodMk (Complex.imCLM.contDiff.comp contDiff_snd)).contDiffAt
    have h₁ : ContDiff ℝ ∞ (fun p : ℂ × ℂ => (gate hc p.2:ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((gate_smooth hc).comp contDiff_snd)
    have h₂ : ContDiff ℝ ∞ (fun p : ℂ × ℂ => carrier s p.1 p.2) := by
      have hc' : ContDiff ℝ ∞ (fun p : ℂ × ℂ => inner ℝ p.1 p.2 / s) :=
        (contDiff_fst.inner ℝ contDiff_snd).div_const s
      exact ((Complex.ofRealCLM.contDiff.comp hc').mul contDiff_const).cexp
    exact (h₁.contDiffAt.mul h₂.contDiffAt).mul H
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually (gate_dead hc hx)] with y hy
  change gate hc y.2 = 0 at hy
  rw [amplitude,hy,Complex.ofReal_zero,zero_mul,zero_mul]

#print axioms gate_dead
#print axioms full_on_input
#print axioms amplitude_smooth
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
