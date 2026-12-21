import ScConjugatedLap

/-!
Lemma 4.2, lines 789–793 and 822–829. Fixed-scale
distributional differentiation and integration by parts
are externalized for the free Laplacian only. The weighted
domain, signs and real commutator scale are proved below.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def freeLap (h : ℝ) (u : Plane → ℂ) (x : Plane) :=
  -((h:ℂ)^2) * ∑ i : Coord, scalarRate (scalarRate u i) i x

/-- Classical Schwartz kernel calculus for the free Laplacian.
For any fixed h and compact smooth symbol, bounded C² spatial
multiplication keeps the kernel and its first two derivatives
square integrable. The Fourier definition of −h²Δ agrees with
weak differentiation. No estimate uniform in h is requested.
Independent reference and Mathlib alignment pending. -/
def FreeTestCalculus : Prop :=
  ∀ h : ℝ, 0 < h → ∀ b : Plane → ℝ, ∀ C F, 0 < C → 0 < F → Axial b C F →
  ∀ B : Op, spatial b B → ∀ a, Regular a → ∀ A : Op, kernelAction A (leftPhase h a) →
  ∃ Y Z : Op,
    kernelAction Y (fun x y ↦ freeLap h (multiplyWave b (fun z ↦ leftPhase h a z y)) x) ∧
    kernelAction Z (fun x y ↦ freeLap h (multiplyWave b (leftPhase h a x)) y) ∧
    (∀ v, free h (B (A v)) (Y v)) ∧
    (∀ v w, free h v w → Z v = A (B w))

variable {b m : Plane → ℝ} {B A : Op} {F : SpatialKernel} {h C D : ℝ}
variable {a : Phase → ℝ}

theorem multiplier_kernel_left (hb : spatial b B) (ha : kernelAction A F) :
    kernelAction (B.comp A) (fun x y ↦ (b x:ℂ)*F x y) := by
  intro f
  filter_upwards [hb (A f),ha f] with x hx he
  simp_rw [mul_assoc]
  exact ⟨he.1.const_mul _,by rw [ContinuousLinearMap.comp_apply,hx,he.2,integral_const_mul]⟩

theorem multiplier_kernel_right (hb : spatial b B) (ha : kernelAction A F) :
    kernelAction (A.comp B) (fun x y ↦ (b y:ℂ)*F x y) := by
  intro f
  filter_upwards [ha (B f)] with x hx
  have he : (fun y ↦ F x y * B f y) =ᵐ[volume]
      fun y ↦ (b y:ℂ)*F x y*f y := by
    filter_upwards [hb f] with y hy
    rw [hy]
    ring
  exact ⟨hx.1.congr he,hx.2.trans (integral_congr_ae he)⟩

theorem physical_products (api : FreeTestCalculus) (hh : 0 < h)
    (p : Weights m) (hp : ∀ x, 0 < m x) (hm : ContDiff ℝ ∞ m)
    (hc : 0 < C) (hd : 0 < D) (hb : Axial (rootReciprocal m) C D)
    (ha : Regular a) (hA : kernelAction A (leftPhase h a)) :
    ∃ X Y : Op,
      kernelAction X
        (leftDivergence h (principalCoeff m) (conjugatePotential m) (leftPhase h a)) ∧
      kernelAction Y
        (rightDivergence h (principalCoeff m) (conjugatePotential m) (leftPhase h a)) ∧
      (∀ f, operator p h (A f) (X f)) ∧ (∀ f g, operator p h f g → Y f = A g) := by
  obtain ⟨X,Y,hX,hY,h₁,h₂⟩ := api h hh _ _ _ hc hd hb p.B p.inverse a ha A hA
  refine ⟨p.B.comp X,Y.comp p.B,equal_kernel (multiplier_kernel_left p.inverse hX) ?_,
    equal_kernel (multiplier_kernel_right p.inverse hY) ?_,?_,?_⟩
  · intro x y
    rw [← conjugated_output hm hp hh ha]
    unfold conjugatedLap freeLap rootReciprocal
    ring
  · intro x y
    rw [← conjugated_input hm hp hh ha]
    unfold conjugatedLap freeLap rootReciprocal
    ring
  · intro f
    change free h (p.B (A f)) (p.T (p.B (X f)))
    rw [root_inverse p hp]
    exact h₁ f
  intro f g he
  change Y (p.B f) = A g
  rw [h₂ _ _ (show free h (p.B f) (p.T g) from he),inverse_root p hp]

theorem physical_graph_commutator (api : FreeTestCalculus) (hh : 0 < h)
    (p : Weights m) (hp : ∀ x, 0 < m x) (hm : ContDiff ℝ ∞ m)
    (hc : 0 < C) (hd : 0 < D) (hb : Axial (rootReciprocal m) C D)
    (ha : Regular a) (hA : kernelAction A (leftPhase h a)) :
    ∃ J : Op, kernelAction J (commKernel h (principalCoeff m) (conjugatePotential m) a) ∧
      ∀ σ : ℝ, CommutesOnGraph (operator p h) σ h A ((σ:ℂ) • J) := by
  obtain ⟨X,Y,hX,hY,h₁,h₂⟩ := physical_products api hh p hp hm hc hd hb ha hA
  refine ⟨(Complex.I/(h:ℂ)) • (X-Y),scale_kernel (subtract_kernel hX hY) _,?_⟩
  intro σ f g he
  refine ⟨X f,h₁ f,?_⟩
  have hr : rate σ h = -((σ:ℂ)*(Complex.I/(h:ℂ))) := by
    unfold rate
    push_cast
    ring
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,h₂ _ _ he,smul_smul,hr,smul_sub]
  simp only [neg_smul]
  abel

#print axioms multiplier_kernel_left
#print axioms multiplier_kernel_right
#print axioms physical_products
#print axioms physical_graph_commutator

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
