import Helmholtz.P1S6AxisContinuation
import Helmholtz.P1S6AxisParity
import Helmholtz.P1S6AxisProfile

/-! Lemma 6.2, lines 2221–2237, 2391–2401. Class C. The signed half turn is an exact consequence of the physical ODE. The transverse momentum reverses along with the transverse position. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))


open Real
variable {e d : E} {a b w l c σ : ℝ}

def Antipodal (e d : E) (l σ : ℝ) (x y : E × E) :=
  inner ℝ e y.1 = inner ℝ e x.1 + σ*π/l ∧
  inner ℝ d y.1 = -inner ℝ d x.1 ∧
  inner ℝ e y.2 = inner ℝ e x.2 ∧
  inner ℝ d y.2 = -inner ℝ d x.2

set_option maxHeartbeats 600000 in
theorem physical_turn (hs : M.Channel e d a b w c) (hc : M.Chart e d a b w l)
    (hl : 0 < l) (hσ : |σ| = 1)
    {x : E × E} (hx : M.Char x) (hu : InStrip e d x.1 a b w)
    (hp : c ≤ σ * inner ℝ e x.2)
    (hv : inner ℝ e x.1 + σ*π/l ∈ Ioo a b) :
    ∃ s : ℝ, 0 < s ∧ Antipodal e d l σ x (M.frozen lee 1 0 s x) ∧
      ∀ r ∈ Icc 0 s, InStrip e d (M.frozen lee 1 0 r x).1 a b w := by
  let p := inner ℝ e x.2
  have hpos : 0 < σ*p := by unfold p;linarith [hs.aperture]
  have hp₁ : p ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hp₂ := hp.trans (le_abs_self _)
  rw [abs_mul,hσ,one_mul] at hp₂
  let s := π/(2*l*(σ*p))
  have hsp : 0 < s := div_pos pi_pos (mul_pos (by positivity) hpos)
  have hangle : 2*l*p*s = σ*π := by
    have hh : σ*(2*l*p*s) = π := by
      rw [show σ*(2*l*p*s) = (2*l*(σ*p))*s by ring]
      exact mul_div_cancel₀ _ (mul_pos (by positivity) hpos).ne'
    have hσ₂ : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
    apply mul_left_cancel₀ (left_ne_zero_of_mul hpos.ne')
    rw [hh,← mul_assoc,← _root_.sq,hσ₂,one_mul]
  have hdist : 2*p*s = σ*π/l := (eq_div_iff hl.ne').mpr (by linarith)
  have hseg := M.lift_segment lee hs hx hu hp₂ (s:=s) (by rw [hdist];exact hv)
  rw [uIcc_of_le hsp.le] at hseg
  let y := fun r => inner ℝ d (M.frozen lee 1 0 r x).1
  let v := fun r => inner ℝ d (M.frozen lee 1 0 r x).2
  have hdv (r : ℝ) (hr : r ∈ Icc 0 s) : HasDerivAt v
      (-(2*l*sinh (l*y r))/cosh (l*y r)^3) r := by
    have hh := M.axis_mom lee d x r
    rw [M.chart_force hc (hseg r hr).1] at hh
    exact hh
  have hk (r : ℝ) (hr : r ∈ Icc 0 s) : p^2 + v r^2 = 1/cosh (l*y r)^2 := by
    unfold p v y
    rw [← (hseg r hr).2.1,hc.basis,M.char_flow lee hx r,hc.profile _ (hseg r hr).1]
  obtain ⟨hcos,hsin⟩ := Axis.phase_angle hσ hangle
  obtain ⟨hy,hv'⟩ := Axis.strip_parity hsp hp₁ hl
    (fun r _ => M.axis_pos lee d x r) hdv hk hcos hsin
  change inner ℝ d (M.frozen lee 1 0 s x).1 = -inner ℝ d (M.frozen lee 1 0 0 x).1 at hy
  change inner ℝ d (M.frozen lee 1 0 s x).2 = -inner ℝ d (M.frozen lee 1 0 0 x).2 at hv'
  rw [M.frozen_init] at hy hv'
  obtain ⟨_,hm,he⟩ := hseg s (right_mem_Icc.mpr hsp.le)
  exact ⟨s,hsp,⟨he.trans (congrArg (fun v => inner ℝ e x.1 + v) hdist),hy,hm,hv'⟩,fun r hr => (hseg r hr).1⟩


#print axioms Antipodal
#print axioms physical_turn
end Model
end Helmholtz.Instability.P1Flow

