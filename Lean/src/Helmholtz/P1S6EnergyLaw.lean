import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Helmholtz.P1S6Lifted

/-! Lemma 6.3, lines 2513–2555. Class C. Energy conservation along the actual Hamiltonian flow. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {r q : E → ℝ} {b : ℝ}

def riesz (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    (E →L[ℝ] ℝ) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem riesz_inner (v : E →L[ℝ] ℝ) (x : E) : inner ℝ x (riesz E v) = v x := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

theorem riesz_le : ‖riesz E‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact ((InnerProductSpace.toDual ℝ E).symm.norm_map v).le

def medium (r q : E → ℝ) (b : ℝ) (z : E) := 1 + r z + b * q z

def push (r q : E → ℝ) (b : ℝ) (z : E) :=
  riesz E (fderiv ℝ r z) + b • riesz E (fderiv ℝ q z)

def energy (r q : E → ℝ) (b : ℝ) (x : E × E) := ‖x.2‖^2 - medium r q b x.1

theorem medium_deriv {z : ℝ → E} {t : ℝ} {p : E} (hr : Differentiable ℝ r)
    (hq : Differentiable ℝ q) (hz : HasDerivAt z ((2:ℝ) • p) t) :
    HasDerivAt (fun s => medium r q b (z s)) (2 * inner ℝ p (push r q b (z t))) t := by
  have ha := (hr (z t)).hasFDerivAt.comp_hasDerivAt t hz
  have hb := (hq (z t)).hasFDerivAt.comp_hasDerivAt t hz
  convert ((ha.const_add 1).add (hb.const_mul b)) using 1 <;> try rfl
  unfold push
  rw [inner_add_right,real_inner_smul_right,riesz_inner,riesz_inner,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  ring

theorem energy_constant {u : ℝ → E × E} (hr : Differentiable ℝ r) (hq : Differentiable ℝ q)
    (ode : ∀ t, HasDerivAt u (velocity (riesz E) r q b (u t)) t)
    (s t : ℝ) : energy r q b (u s) = energy r q b (u t) := by
  have hd (a : ℝ) : HasDerivAt (fun w => energy r q b (u w)) 0 a := by
    have hz : HasDerivAt (fun w => (u w).1) ((2:ℝ) • (u a).2) a := (ode a).fst
    have hp : HasDerivAt (fun w => (u w).2) (push r q b (u a).1) a := (ode a).snd
    have h := hp.norm_sq.sub (medium_deriv (b:=b) hr hq hz)
    rw [sub_self] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt)
    (fun a => (hd a).deriv) s t

#print axioms riesz
#print axioms riesz_inner
#print axioms riesz_le
#print axioms medium
#print axioms push
#print axioms energy
#print axioms medium_deriv
#print axioms energy_constant
end Helmholtz.Instability.P1Flow

