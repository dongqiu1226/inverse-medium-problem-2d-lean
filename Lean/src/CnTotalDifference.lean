import CnGrafOperators

/-!
Lemma 2.2, lines 429–441, and Lemma 3.2, line 642. The contrast acts on
the incident superposition when the left side contains the full medium.
No support radius, smoothness or uniqueness hypothesis enters this step.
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


variable {n : Medium} {k : ℝ} {U : TotalField} {u v : Field}

theorem free_to_total (hu : rawForced k n u 0) (hv : rawForced k 1 v 0) :
    rawForced k n (u-v) (defect n k v) := by
  intro φ hφ hφ'
  let f := fun x ↦ u x*(-lap φ x-(k:ℂ)^2*(n x:ℂ)*φ x)-(0:Field) x*φ x
  let p := fun x ↦ v x*(-lap φ x-(k:ℂ)^2*((1:Medium) x:ℂ)*φ x)-(0:Field) x*φ x
  have hf : zeroTest f := hu φ hφ hφ'
  have hp : zeroTest p := hv φ hφ hφ'
  have he := hf.add (hp.scale (-1))
  have hh : (f + fun x ↦ (-1:ℂ)*p x) =
      (fun x ↦ (u-v) x*(-lap φ x-(k:ℂ)^2*(n x:ℂ)*φ x)-defect n k v x*φ x) := by
    funext x
    simp only [f,p,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,Pi.one_apply,
      Complex.ofReal_one,defect]
    ring
  rw [hh] at he
  exact he

theorem total_difference (hP : Herglotz) (hk : 0 < k) (hU : totalSolution n k U)
    (g : CircleL2) :
    rawForced k n (synthesisValue U g-planeWaves k g) (defect n k (planeWaves k g)) ∧
      radiates (1/k) (synthesisValue U g-planeWaves k g) :=
  ⟨free_to_total (zero_forcing hk (hU g).2.1) (hP _ hk g).2,(hU g).2.2⟩

#print axioms free_to_total
#print axioms total_difference

end Helmholtz.Direct.Comparison
end
