import CnLippmann

/-!
Pass from the original individual fields at each incidence to the common
operator convention totalSolution of the cut resolvent. The signs and powers
of k in the physical and semiclassical test problems are derived explicitly.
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


variable {H : Profile} {F : Forward} {n : Medium} {k : ℝ} {U : TotalField}
variable {u p : Field}

theorem add_incident (h : rawForced k 1 (u-p) (defect n k u)) (hp : rawForced k 1 p 0) :
    rawForced k n u 0 := by
  intro φ hφ hs
  let A := fun x ↦ -lap φ x - (k:ℂ)^2 * (((1:Medium) x):ℂ)*φ x
  have h₁ : zeroTest (fun x ↦ (u-p) x*A x-defect n k u x*φ x) := h φ hφ hs
  have h₂ : zeroTest (fun x ↦ p x*A x - (0:Field) x*φ x) := hp φ hφ hs
  have he := h₁.add h₂
  have hh :
      ((fun x ↦ (u-p) x*A x-defect n k u x*φ x)+(fun x ↦ p x*A x-(0:Field) x*φ x)) =
      (fun x ↦ u x*(-lap φ x-(k:ℂ)^2*(n x:ℂ)*φ x) - (0:Field) x*φ x) := by
    funext x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply,A,defect,Pi.one_apply,Complex.ofReal_one]
    ring
  rw [hh] at he
  exact he

theorem equation_scale (hk : 0 < k) (h : rawForced k n u 0) :
    equation (1/k) n u 0 := by
  intro φ hφ hs
  have hi : zeroTest
      (fun x ↦ u x*(-lap φ x-(k:ℂ)^2*(n x:ℂ)*φ x) - (0:Field) x*φ x) := h φ hφ hs
  have he := hi.scale (((k:ℂ)^2)⁻¹)
  have h₀ : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hh :
      (fun x ↦ ((k:ℂ)^2)⁻¹ *
        (u x*(-lap φ x-(k:ℂ)^2*(n x:ℂ)*φ x) - (0:Field) x*φ x)) =
        (fun x ↦ u x*testAction (1/k) n φ x) := by
    funext x
    simp only [testAction,Pi.zero_apply,Complex.ofReal_div,Complex.ofReal_one]
    field_simp <;> ring
  rw [hh] at he
  exact he

theorem observed_rows (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hG : FreeGreen H) (hP : Herglotz) (hk : 0 < k)
    (hn : OriginalMedium n) (hu : Observes F n k U) :
    totalSolution n k U := by
  intro g
  obtain ⟨hw,hr⟩ := outgoing_response h d hl hG hk hn hu g
  exact ⟨synthesis_cont hu.1 g,equation_scale hk (add_incident hw (hP k hk g).2),hr⟩

theorem physical_rows (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hG : FreeGreen H) (hP : Herglotz) (hc : DirectLocal) (hk : 0 < k)
    (hn : OriginalMedium n) (hu : Physical F n k U) :
    totalSolution n k U :=
  observed_rows h d hl hG hP hk hn (physical_observations hc hk hn hu)

#print axioms add_incident
#print axioms equation_scale
#print axioms observed_rows
#print axioms physical_rows

end Helmholtz.Direct.Comparison
end
