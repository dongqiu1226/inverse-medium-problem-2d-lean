import Helmholtz.P1S4CoreMixed
import Helmholtz.P1S4Spatial
import Helmholtz.P1S4ScreenRead

/-! Lemma 4.4, C. From local operator norms to the pointwise
bound for one genuine normalized kernel. The loss is r⁻⁴ on
balls of radius h r², independent of the dilation parameter. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Embed Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Profile
open scoped Real InnerProduct
namespace Helmholtz.P1S4Local

def localized (m : ℝ → Plane → ℝ) (b : Symbol) (χ : ℝ → ℝ) (h s : ℝ)
    (x y : Plane) (R : ℝ) :=
  localOp (projection b h x * operator m χ h s) x y R

variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b : Symbol}
    {D : Op} {u v : Plane → State} {A B C E F h t r R : ℝ} {x y : Plane}

theorem kernel_cost (hb : Pure b) (hh : 0 < h)
    (hd : Decodes b χ (resolvent (m h) h) h (core m b χ h))
    (hc : ContinuousThree (core m b χ h))
    (hu : Read (projection b h x) u (A/h)) (hu' : Modulus u h E)
    (he : u x = fixedRow b h x)
    (hv : Read D v (B/h)) (hv' : Modulus v h F)
    {L : Op} (hl : ‖L‖ ≤ C) (ha : operator m χ h (h*tau t) = L * D†)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : h*r^2 ≤ R) (y : Plane) :
    ‖core m b χ h x y t‖ ≤ (E*B+A*F)*C*r +
      ‖localized m b χ h (h*tau t) x y R‖ / (r^4*P1S4Mean.unitArea) := by
  rw [core_mixed hb hh hd hc hv ha,← he,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg hh.le]
  obtain ⟨h₁,h₂⟩ := hu.mixed hv L
  have h₃ := local_point (x:=x) (y:=y) h₁ h₂ (by positivity : 0 < h*r^2) hs
    (fun z hz w hw => hu.variation hv hu' hv' hl hr.le hr'
      (by rw [dist_comm]; exact mem_closedBall.mp hz)
      (by rw [dist_comm]; exact mem_closedBall.mp hw))
  rw [mul_assoc (projection b h x),← ha] at h₃
  refine (mul_le_mul_of_nonneg_left h₃ (sq_nonneg h)).trans_eq ?_
  have hp := P1S4Mean.unit_pos
  unfold localized P1S4Mean.area
  field_simp

theorem core_point (hm : Smoothing m) (H : Profile χ) (hb : Pure b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y t r R, 0 < r → r ≤ 1 → h*r^2 ≤ R →
    ‖core m b χ h x y t‖ ≤ M*r +
      ‖localized m b χ h (h*tau t) x y R‖ / (r^4*P1S4Mean.unitArea) := by
  obtain ⟨A,E,hA,hE,h₁⟩ := screen_read hb
  obtain ⟨c,C,hc,hC,h₂⟩ := hm.1
  obtain ⟨D,hD,h₃⟩ := derivative hm
  obtain ⟨B,hB,h₄⟩ := norm_bound (lift_cont H.smooth.continuous) (lift_compact H.compact)
  have hp := constant_nonneg hc C
  have hq := regular_nonneg hc hC hD.le
  refine ⟨(E*constant c C+A*regularCost c C D)*(C/c*B),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₂,h₃,(core_freezing hm H hb).1,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with h hh hj hk hu hone x y t r R hr hr' hs
  have hh' : 0 < h := hh
  obtain ⟨J⟩ := exists_model h hc hC hj.1.continuous hj.2
  obtain ⟨u,h₅,h₆,h₇⟩ := h₁ h hh' x
  obtain ⟨v,h₈,h₉⟩ := J.read_modulus hh' (show h < 1 from hone).le hD.le
    (fun p q => hk q p)
  let L := J.J * propagator J.J (lifted χ) h (h*tau t)
  have hL : ‖L‖ ≤ C/c*B :=
    (norm_mul_le _ _).trans (mul_le_mul J.norm_J (h₄ _ _ _) (norm_nonneg _) (by positivity))
  have he : operator m χ h (h*tau t) = L * J.J† := by
    rw [operator,J.realizes,factor J.adjoint H.smooth.continuous H.compact H.positive,J.self_J]
  exact kernel_cost hb hh' hu.2 hu.1 h₅ h₆ h₇ h₈ h₉ hL he hr hr' hs y

#print axioms kernel_cost
#print axioms core_point
end Helmholtz.P1S4Local
end
