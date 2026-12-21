import CnFourFive

/-!
Lemma 3.2 lines 635–641. Calculate the weak commutator using the tests χφ
and (∂ᵢχ)φ. All products below are bilinear. The source is annular even if
the L² representatives of first derivatives have arbitrary values off the disk.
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


def commutator (u : Field) (D : FirstJet) : Field :=
  fun x ↦ -lap χ x*u x-2*(dx 0 χ x*D 0 x+dx 1 χ x*D 1 x)

theorem commutator_annular (u : Field) (D : FirstJet) : Annular (commutator u D) := by
  intro y h
  have hz (hy : ‖y‖ < 4 ∨ 5 < ‖y‖) : False := by
    apply h
    simp [commutator,χ_lap hy,χ_dx _ hy]
  exact ⟨le_of_not_gt fun hy ↦ hz (.inl hy),le_of_not_gt fun hy ↦ hz (.inr hy)⟩

def differentiated (u : Field) (D : FirstJet) (φ : Field) (i : Fin 2) (x : Plane) :=
  u x*dx i (dx i χ*φ) x + D i x*(dx i χ*φ) x

def tested (n : Medium) (u : Field) (k : ℝ) (φ : Field) (x : Plane) :=
  u x * (-lap (χ*φ) x-(k:ℂ)^2*(n x:ℂ)*(χ*φ) x)

theorem commutator_identity (n : Medium) (u : Field) (D : FirstJet)
    (k : ℝ) {φ : Field} (hφ : ContDiff ℝ ∞ φ) :
    (fun x ↦ (χ*u) x * (-lap φ x-(k:ℂ)^2*(n x:ℂ)*φ x) - commutator u D x * φ x) =
    (tested n u k φ + fun x ↦ (2:ℂ)*
      (differentiated u D φ 0 + differentiated u D φ 1) x) := by
  funext x
  simp only [tested,commutator,differentiated,Pi.add_apply,Pi.mul_apply,
    lap_product χ_smooth hφ,dx_mul 0 (dx_smooth 0 χ_smooth) hφ,
    dx_mul 1 (dx_smooth 1 χ_smooth) hφ,lap_dx χ_smooth]
  ring

theorem commutator_equation {n : Medium} {u : Field} {D : FirstJet} {k : ℝ}
    (hu : LocalEquation 6 n (k:ℂ) u) (hd : ∀ i, WeakPartial 6 i u (D i)) :
    rawForced k n (χ*u) (commutator u D) := by
  intro φ hφ _
  have h₀ : zeroTest (tested n u k φ) := hu _ (cutoff_test hφ)
  have hi (i : Fin 2) : zeroTest (differentiated u D φ i) := hd i _ (slope_test hφ i)
  have he := h₀.add (((hi 0).add (hi 1)).scale 2)
  rw [← commutator_identity n u D k hφ] at he
  exact he

theorem cutoff_radiates (u : Field) (k : ℝ) : radiates (1/k) (χ*u) := by
  have hz : (χ*u) =ᶠ[Bornology.cobounded Plane] (fun _ ↦ (0:ℂ)) := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (5:ℝ))]
      with x hx
    rw [Pi.mul_apply,χ_zero hx,zero_mul]
  have hv : ∀ᶠ x in Bornology.cobounded Plane, (χ*u) =ᶠ[𝓝 x] fun _ ↦ (0:ℂ) := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (5:ℝ))]
      with x hx
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    rw [Pi.mul_apply,χ_zero hy,zero_mul]
  constructor
  · filter_upwards [hv] with x hx
    have h : DifferentiableAt ℝ (fun _ : Plane ↦ (0:ℂ)) x := by fun_prop
    exact h.congr_of_eventuallyEq hx
  · apply tendsto_const_nhds.congr'
    filter_upwards [hv,hz] with x hx hy
    simp [radial,hx.fderiv_eq,hy]

#print axioms commutator_annular
#print axioms commutator_identity
#print axioms commutator_equation
#print axioms cutoff_radiates

end Helmholtz.Direct.Comparison
end
