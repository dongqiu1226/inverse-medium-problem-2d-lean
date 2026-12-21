import NextB3Kernel
import GeWKBOpenChart

/-! A polar inverse is only local in angle. Show that the three
quantities pulled back along any two lifts agree, including the full
transport integral for the secondary coefficient. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.OpticalWKB
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1300000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ → ℝ → E}
  {j : Polar} {d : ℝ} {X : ChartMap}

def Repeats (d : ℝ) (a : ℝ → ℝ → E) := ∀ s, Function.Periodic (a s) d

theorem periodic_deriv {f : ℝ → E} (hf : Function.Periodic f d) :
    Function.Periodic (deriv f) d := by
  intro t
  by_cases h : DifferentiableAt ℝ f (t+d)
  · have hh := h.hasDerivAt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).add_const d)
    have he : (f ∘ fun x => x+d) = f := funext hf
    rw [he] at hh
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul]
      using hh.deriv.symm
  have h' : ¬DifferentiableAt ℝ f t := by
    intro hg
    have hd : DifferentiableAt ℝ f (t+d-d) := by simpa
    have he : (f ∘ fun x => x-d) = f := by
      funext x
      simpa only [Function.comp_apply,sub_add_cancel] using (hf (x-d)).symm
    have hv := hd.comp (t+d) ((differentiableAt_id).sub_const d)
    change DifferentiableAt ℝ (f ∘ fun x => x-d) (t+d) at hv
    rw [he] at hv
    exact h hv
  rw [deriv_zero_of_not_differentiableAt h,deriv_zero_of_not_differentiableAt h']

theorem Repeats.turn (h : Repeats d a) : Repeats d (angular a) :=
  fun s => periodic_deriv (h s)

theorem Repeats.forward (h : Repeats d a) : Repeats d (radial a) := by
  intro s θ
  have he : (fun t => a t (θ+d)) = fun t => a t θ := funext fun t => h t θ
  rw [radial,radial,he]

theorem Repeats.density (h : Repeats d X) (n : ScalarField) :
    Repeats d (angularDensity n X) := by
  intro s θ
  simp only [angularDensity,h s θ,h.turn s θ,h.forward s θ]

theorem Repeats.lead (h : Repeats d j) : Repeats d (leading j) := by
  intro s θ
  simp only [leading,h s θ]

theorem Repeats.force (h : Repeats d j) : Repeats d (forcing j) := by
  intro s θ
  simp only [forcing,lap,jac,invSq,Helmholtz.Simple.OpticalWKB.drift,h s θ,
    h.forward s θ,h.turn s θ,h.lead s θ,h.lead.forward s θ,h.lead.forward.forward s θ,
    h.lead.turn s θ,h.lead.turn.turn s θ]

theorem Repeats.both (h : Repeats d j) (r s θ : ℝ) :
    principal j s (θ+d) = principal j s θ ∧
    secondary j r s (θ+d) = secondary j r s θ := by
  have he : (fun t => forcing j t (θ+d)) = fun t => forcing j t θ :=
    funext fun t => h.force t θ
  simp only [Helmholtz.Paper.WKB.principal,secondary,scaleField,OpticalWKB.correction,primitive,h.lead s θ,he,and_self]

#print axioms Repeats.both
end Helmholtz.Simple.Upper.Defect.Cone
end
