import CnGreenRapid
import CnJointContinuity
import CnMeasuredComparison

/-!
Paper Lemma 2.3, lines 530–556, with the fields of lines 141–165.
Physical is exactly the total equation, Sommerfeld condition and pattern for
every direction at the fixed frequency. DirectLocal is a fixed-medium local
estimate. No uniform constant comes from it. Graf is used at radii larger
than 1 only. The second conclusion holds at all positive frequencies.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


open Helmholtz.Optimality.AngularParity.Disk.Wide (InteriorGraf)

def OriginalMedium (n : Medium) : Prop :=
  ContDiff ℝ 1 n ∧ (∀ x, 0 < n x) ∧ (∀ x, 1 < ‖x‖ → n x = 1)

def DirectLocal : Prop :=
  ∀ n : Medium, OriginalMedium n → ∀ k : ℝ, 0 < k → LocalSource n k

def GrafFormula (H : Profile) : Prop :=
  ∀ k b : ℝ, 0 < k → 0 < b → InteriorGraf H k b

theorem physical_observations {n : Medium} {k : ℝ} {u : TotalField} {F : Forward}
    (hl : DirectLocal) (hk : 0 < k) (hn : OriginalMedium n) (hu : Physical F n k u) :
    Observes F n k u :=
  hu.observes hn.1.continuous hn.2.2 (hl _ hn _ hk)

theorem lemma_2_3 {H : Profile} (h : Nicholson H) (d : Relations H) (ho : ExteriorModes H)
    (hP : CircleParseval) (hl : DirectLocal) (hg : GrafFormula H) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, k₀ ≤ k → ∀ (F : Forward) (n m : Medium) (u v : TotalField),
      OriginalMedium n → OriginalMedium m → Physical F n k u → Physical F m k v →
      error F n m k ≤ C*nearError k u v) ∧
    (∀ a b L : ℝ, 1 < a → a < b → 0 < L → ∃ C : ℝ, 0 < C ∧
      ∀ k : ℝ, 0 < k → ∀ z : Plane, ‖z‖ ≤ 1 → ∀ j : ℤ, a*k < (j.natAbs:ℝ) →
      ‖normalized (kernelLine H k b z) j‖ ≤ C * (k+j.natAbs:ℝ)^(-L)) := by
  constructor
  · obtain ⟨C,hC,he⟩ := measured_comparison h d ho hP hk₀
    refine ⟨C,hC,?_⟩
    intro k hk F n m u v hn hm hu hv
    exact he _ hk F n m u v hn.2.2 hm.2.2 (physical_observations hl (hk₀.trans_le hk) hn hu)
      (physical_observations hl (hk₀.trans_le hk) hm hv)
  · intro a b L ha hab hL
    obtain ⟨C,hC,he⟩ := green_rapid h ha hab hL
    refine ⟨C,hC,?_⟩
    intro k hk
    exact he k hk (hg k b hk (zero_lt_one.trans (ha.trans hab)))

#print axioms physical_observations
#print axioms lemma_2_3

end Helmholtz.Direct.Comparison
end
