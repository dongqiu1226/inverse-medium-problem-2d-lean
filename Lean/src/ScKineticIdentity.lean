import ScMomentumIBP

/-!
Lemma 4.2, equation (823). The derivative of the
kinetic symbol contains a term with coefficient 2. It
cancels the first derivatives of u from the divergence
operator. This cancellation is made at the level of
Fourier kernels.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {a b : Phase → ℝ}

theorem lap_derivative (ha : Regular a) (i : Coord) (z : Phase) :
    dpSym (lapSym a) i z =
      2*momentumSym a i z + lapSym (dpSym a i) z := by
  let p := fun t : ℝ ↦ z.2+t • axis i
  let q := fun t : ℝ ↦ (z.1,p t)
  have h₁ : HasDerivAt p (axis i) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add z.2
  have h₂ : HasDerivAt q ((0:Plane),axis i) 0 :=
    (hasDerivAt_const (0:ℝ) z.1).prodMk h₁
  have h₃ := ((ha.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) h₂
  have h₄ := (h₁.inner ℝ h₁).mul h₃
  have h₅ := (((regular_lap ha).smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) h₂
  simp only [real_inner_self_eq_norm_sq] at h₄
  have he := h₅.unique h₄
  simp only [q,p,Function.comp_apply,zero_smul,add_zero,Prod.mk.eta,real_inner_comm z.2] at he
  unfold dpSym symStep momentumSym component lapSym
  exact he.trans (by ring)

theorem left_integrand (ha : Regular a) (h : ℝ) (x y : Plane) :
    Integrable (fun p ↦ posPhase (diagonalScale (phaseScale h) x y) p * (a (x,p):ℂ)) := by
  obtain ⟨hc,hk⟩ := complex_symbol_data ha.smooth ha.compact
  exact ((phase_cont _).mul (row_symbol_smooth hc x).continuous).integrable_of_hasCompactSupport
    (phase_compact (row_symbol_compact hk x) _)

theorem phase_linear {g : Phase → ℝ} (ha : Regular a) (hb : Regular b)
    (h : ℝ) (x y : Plane) (c d : ℝ)
    (he : ∀ p : Plane, g (x,p) = c*a (x,p) + d*b (x,p)) :
    leftPhase h g x y = (c:ℂ)*leftPhase h a x y + (d:ℂ)*leftPhase h b x y := by
  let F := fun p : Plane ↦ posPhase (diagonalScale (phaseScale h) x y) p
  have eq : (fun p ↦ F p * (g (x,p):ℂ)) =
      fun p ↦ (c:ℂ)*(F p*(a (x,p):ℂ)) + (d:ℂ)*(F p*(b (x,p):ℂ)) := by
    funext p
    rw [he]
    push_cast
    ring
  unfold leftPhase inverseIntegral symbolRow complexPhaseSymbol
  unfold F at eq
  rw [eq,integral_add ((left_integrand ha h x y).const_mul _)
    ((left_integrand hb h x y).const_mul _),integral_const_mul,integral_const_mul]
  ring

theorem kinetic_identity (ha : Regular a) (i : Coord) {h : ℝ} (hh : 0 < h)
    (x y : Plane) :
    (Complex.I/(h:ℂ)) * (component (x-y) i:ℂ) * leftPhase h (lapSym a) x y =
      -(2*leftPhase h (momentumSym a i) x y + leftPhase h (lapSym (dpSym a i)) x y) := by
  have hd : Regular (dpSym a i) := regular_step ha _
  have he := phase_linear (g := dpSym (lapSym a) i) (regular_momentum ha i)
    (regular_lap hd) h x y 2 1 (fun p ↦ by rw [lap_derivative ha i,one_mul])
  rw [kernel_ibp (regular_lap ha) hh] at he
  push_cast at he
  linear_combination -he

#print axioms lap_derivative
#print axioms left_integrand
#print axioms phase_linear
#print axioms kinetic_identity

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
