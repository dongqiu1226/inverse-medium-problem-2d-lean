import WaCutFamily

/-!
Lemma 2.2, line 430. The external uniqueness principle concerns one
homogeneous radiating solution only. Right-hand-side representatives
may differ on any null set. The outgoing condition is subtracted in its
actual Sommerfeld normalization.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff
open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent
open Helmholtz.Concentration.Virial
namespace Helmholtz.WaveWindow.Control

def HomogeneousUnique : Prop :=
  ∀ m : Coef, ContDiff ℝ 1 m → (∀ x, 0 < m x) → flatOutside m (3/2) →
    ∀ k : ℝ, 0 < k → ∀ u : Node → ℂ, Continuous u →
      rawForced k m u 0 → radiates (1/k) u → u = 0

def DiskUnique : Prop :=
  ∀ (m : Coef) (k S : ℝ) (u v F H : Node → ℂ),
    OutgoingDisk m u F k S → OutgoingDisk m v H k S → F =ᵐ[volume] H → u = v

variable {m : Coef} {k S : ℝ} {u v F H : Node → ℂ}

theorem homogeneous_difference (hu : rawForced k m u F) (hv : rawForced k m v H)
    (he : F =ᵐ[volume] H) : rawForced k m (u-v) 0 := by
  intro φ hφ hs
  let T := fun x ↦ -lap φ x - (k:ℂ)^2*(m x:ℂ)*φ x
  let f := fun x ↦ u x*T x-F x*φ x
  let g := fun x ↦ v x*T x-H x*φ x
  let d := fun x ↦ (u-v) x*T x-(0 : Node → ℂ) x*φ x
  have hf : Integrable f ∧ (∫ x, f x) = 0 := hu φ hφ hs
  have hg : Integrable g ∧ (∫ x, g x) = 0 := hv φ hφ hs
  have hh : (fun x ↦ f x-g x) =ᵐ[volume] d := by
    filter_upwards [he] with x hx
    simp only [f,g,d,hx,Pi.sub_apply,Pi.zero_apply]
    ring
  change Integrable d ∧ (∫ x, d x) = 0
  refine ⟨(hf.1.sub hg.1).congr hh,?_⟩
  rw [← integral_congr_ae hh,integral_sub hf.1 hg.1,hf.2,hg.2,sub_zero]

theorem disk_unique (h : HomogeneousUnique) : DiskUnique := by
  intro m k S u v F H hu hv he
  apply sub_eq_zero.mp
  exact h m hu.smooth hu.lower hu.flat k hu.positive (u-v)
    (hu.continuousU.sub hv.continuousU)
    (homogeneous_difference hu.weak hv.weak he) (hu.outgoing.sub hv.outgoing)

#print axioms homogeneous_difference
#print axioms disk_unique

end Helmholtz.WaveWindow.Control
end
