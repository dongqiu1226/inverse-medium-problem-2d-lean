import CnActualData

/-!
Lemma 2.3 first assertion, lines 141–165. Derive the physical compact-source
equation for the difference of any two incidence angles. Derivatives in the
Sommerfeld condition are genuine radial derivatives.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


def Physical (F : Forward) (n : Medium) (k : ℝ) (u : TotalField) :=
  ∀ α : ℝ, OutgoingSolution n k α (fun x ↦ u x α) ∧
    Pattern k (scatter k u α) (fun β ↦ F n k β α)

def residual (n : Medium) (k : ℝ) (v : Field) (x : Plane) :=
  laplace v x + (k:ℂ)^2 * (n x:ℂ) * v x

def sourceValue (n : Medium) (k : ℝ) (α : ℝ) (x : Plane) :=
  (k:ℂ)^2 * (1-(n x:ℂ)) * inc k α x

variable {F : Forward} {n : Medium} {k : ℝ} {u : TotalField}

theorem radial_derivative_sub {v w : Field} (hv : ContDiff ℝ 2 v)
    (hw : ContDiff ℝ 2 w) (ρ β : ℝ) :
    deriv (fun r : ℝ ↦ (v-w) (r • axis β)) ρ =
      deriv (fun r : ℝ ↦ v (r • axis β)) ρ-deriv (fun r : ℝ ↦ w (r • axis β)) ρ := by
  have ha : Differentiable ℝ (fun r : ℝ ↦ r • axis β) :=
    by fun_prop
  exact ((((hv.differentiable (by norm_num)).comp ha) ρ).hasDerivAt.sub
    (((hw.differentiable (by norm_num)).comp ha) ρ).hasDerivAt).deriv

theorem sommerfeld_difference {v w : Field} (hv : ContDiff ℝ 2 v)
    (hw : ContDiff ℝ 2 w) (h : Sommerfeld k v) (g : Sommerfeld k w) :
    Sommerfeld k (v-w) := by
  intro ε hε
  obtain ⟨R,hR,hr⟩ := h (ε/2) (half_pos hε)
  obtain ⟨S,hS,hs⟩ := g (ε/2) (half_pos hε)
  refine ⟨max R S,lt_max_of_lt_left hR,?_⟩
  intro ρ hρ β
  have he := norm_sub_le
    ((Real.sqrt ρ:ℂ) * (deriv (fun r : ℝ ↦ v (r • axis β)) ρ -
      Complex.I * (k:ℂ) * v (ρ • axis β)))
    ((Real.sqrt ρ:ℂ) * (deriv (fun r : ℝ ↦ w (r • axis β)) ρ -
      Complex.I * (k:ℂ) * w (ρ • axis β)))
  have hb := he.trans_lt (add_lt_add (hr ρ ((le_max_left _ _).trans hρ) β)
    (hs ρ ((le_max_right _ _).trans hρ) β))
  rw [add_halves] at hb
  rw [radial_derivative_sub hv hw,Pi.sub_apply]
  simpa only [mul_sub, sub_sub_sub_comm] using hb

theorem Physical.smooth (h : Physical F n k u) (α : ℝ) :
    ContDiff ℝ 2 (scatter k u α) :=
  (h α).1.1.1.sub (incident_smooth k α)

theorem Physical.source_residual (h : Physical F n k u) (α : ℝ) (x : Plane) :
    residual n k (scatter k u α) x = sourceValue n k α x := by
  let v : Field := fun y ↦ u y α
  have he : scatter k u α = v-inc k α := rfl
  rw [residual,he,laplace_sub (h α).1.1.1 (incident_smooth k α),laplace_inc,Pi.sub_apply,
    sourceValue]
  have h₁ : laplace v x + (k:ℂ)^2 * (n x:ℂ) * v x = 0 := (h α).1.1.2 x
  linear_combination h₁

theorem Physical.difference (h : Physical F n k u) (α β : ℝ) :
    ContDiff ℝ 2 (scatter k u α-scatter k u β) ∧
    Sommerfeld k (scatter k u α-scatter k u β) ∧
    ∀ x, residual n k (scatter k u α-scatter k u β) x =
      sourceValue n k α x-sourceValue n k β x := by
  refine ⟨(h.smooth α).sub (h.smooth β),sommerfeld_difference (h.smooth α)
    (h.smooth β) (h α).1.2 (h β).1.2,?_⟩
  intro x
  rw [← h.source_residual α x,← h.source_residual β x,residual,residual,residual,
    laplace_sub (h.smooth α) (h.smooth β),Pi.sub_apply]
  ring

#print axioms radial_derivative_sub
#print axioms sommerfeld_difference
#print axioms Physical.smooth
#print axioms Physical.source_residual
#print axioms Physical.difference

end Helmholtz.Direct.Comparison
end
