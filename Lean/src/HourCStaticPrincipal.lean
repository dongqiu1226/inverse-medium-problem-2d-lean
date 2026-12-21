import HourCStaticLocal

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}


/-!
A generic scalar function q of a positive reciprocal elliptic
symbol has two first product contractions. Their signs come from
the left quantization convention. The following verification avoids
the need to identify coordinate bases in two copies of the plane.
-/
def Canonical (f : Pair → ℝ) (V : Pair → Pair) : Prop :=
  ∀ z : Pair, ∀ v : Plane,
    HasDerivAt (fun r : ℝ => f (z.1,z.2+r • v)) (inner ℝ (V z).1 v) 0 ∧
    HasDerivAt (fun r : ℝ => f (z.1+r • v,z.2)) (-inner ℝ (V z).2 v) 0

def field (q : ℝ → ℝ) (a : Plane → ℝ) (z : Pair) :=
  let r := reciprocal a z
  (-deriv q r) • (r^2 • Hamilton a z)

theorem field_canonical {q : ℝ → ℝ} (hq : Differentiable ℝ q)
    (ha : Differentiable ℝ a) (hp : ∀ x, 0 < a x) :
    Canonical (q ∘ reciprocal a) (field q a) := by
  intro z v
  have step (x : Plane) : HasDerivAt (fun r : ℝ => x+r • v) v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h₀ := hp z.1
  have hd : 0 < a z.1 + ‖z.2‖^2 := by positivity
  have hx : HasDerivAt (fun r : ℝ => a (z.1+r • v)) (fderiv ℝ a z.1 v) 0 := by
    simpa only [Function.comp_def,zero_smul,add_zero] using!
      (ha _).hasFDerivAt.comp_hasDerivAt 0 (step z.1)
  have hξ : HasDerivAt (fun r : ℝ => ‖z.2+r • v‖^2) (2*inner ℝ z.2 v) 0 := by
    simpa only [zero_smul,add_zero] using! (step z.2).norm_sq
  constructor
  · have hh := (hasDerivAt_const (0:ℝ) (a z.1)).div (hξ.const_add (a z.1))
      (by simpa only [zero_smul,add_zero] using hd.ne')
    have h := (hq _).hasDerivAt.comp (0:ℝ) hh
    convert h using 1 <;> try rfl
    simp only [Pi.div_apply,field,Prod.smul_fst,Hamilton,real_inner_smul_left,reciprocal,zero_smul,add_zero]
    field_simp
    ring
  have hh := hx.div (hx.add_const (‖z.2‖^2)) (by simpa only [zero_smul,add_zero] using hd.ne')
  have h := (hq _).hasDerivAt.comp (0:ℝ) hh
  convert h using 1 <;> try rfl
  simp only [Pi.div_apply,field,Prod.smul_snd,Hamilton,real_inner_smul_left,inner_gradient_left,reciprocal,
    zero_smul,add_zero]
  field_simp
  ring

theorem clock_canonical (p : Program χ) (ha : ContDiff ℝ ∞ a) (hp : ∀ x, 0 < a x) :
    Canonical (P1S4Exterior.profile p ∘ reciprocal a) (clockField p a) := by
  have hs : ContDiff ℝ 1 (P1S4Exterior.profile p) :=
    Complex.reCLM.contDiff.comp (p.q.smooth _)
  exact field_canonical (hs.differentiable one_ne_zero) (ha.differentiable (by simp)) hp

#print axioms field_canonical
#print axioms clock_canonical
end Helmholtz.StaticConstruction
end
