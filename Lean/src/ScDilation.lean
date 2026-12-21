import ScGraphRegularity

/-!
Lemma 4.2, lines 811–818. Exact unitary spatial dilation on
the physical plane. The input is the usual Fourier scaling
identity and preservation of null sets. All weight conversion
and the conjugation of a multiplication operator are proved.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


def rescale (a : ℝ) (n : Plane → ℝ) (x : Plane) := n (a • x)

def DilationOn (T : Frame) (a : ℝ) : Prop :=
  (∀ f : Signal, ∀ᵐ x ∂(volume : Measure Plane), T f x = (a:ℂ)*f (a • x)) ∧
  (∀ f : Signal, ∀ᵐ ξ ∂(volume : Measure Plane),
    physical (T f) ξ = ((a⁻¹:ℝ):ℂ)*physical f (a⁻¹ • ξ))

def NullPull (a : ℝ) : Prop :=
  ∀ P : Plane → Prop, (∀ᵐ x ∂(volume : Measure Plane), P x) →
    ∀ᵐ x ∂(volume : Measure Plane), P (a • x)

/-- Plancherel scaling in dimension two. -/
def FourierDilation : Prop :=
  ∀ a : ℝ, 0 < a →
    NullPull a ∧ NullPull a⁻¹ ∧ ∃ T : Frame, DilationOn T a ∧ DilationOn T.symm a⁻¹

def conjugate (T : Frame) (A : Op) :=
  T.toLinearIsometry.toContinuousLinearMap.comp
    (A.comp T.symm.toLinearIsometry.toContinuousLinearMap)

variable {T : Frame} {A : Op} {a h D : ℝ} {n : Plane → ℝ}

theorem dilated_multiplication (ht : DilationOn T a) (hp : NullPull a)
    (ha : spatial n A) : spatial (rescale a n) (conjugate T A) := by
  intro f
  have hd := hp _ (ha (T.symm f))
  have hv := ht.1 (T.symm f)
  rw [T.apply_symm_apply] at hv
  filter_upwards [ht.1 (A (T.symm f)),hd,hv] with x hx he hf
  change T (A (T.symm f)) x = (n (a • x) : ℂ) * f x
  rw [hx,he,hf]
  ring

theorem dilated_weight {r s : ℝ} (he : r*a⁻¹ = s) (j : ℕ) (ξ : Plane) :
    orderSymbol r j (a⁻¹ • ξ) = orderSymbol s j ξ := by
  unfold orderSymbol scaled
  rw [smul_smul,mul_assoc,he]

theorem dilated_mass (ht : DilationOn T a) (hp : NullPull a⁻¹)
    {r s : ℝ} (he : r*a⁻¹ = s) {j : ℕ} {u : Signal}
    (hu : orderMass r j u D) : orderMass s j (T u) D := by
  obtain ⟨v,hv,hf⟩ := hu
  obtain ⟨w,hw⟩ := physicalFrame.surjective v
  have hw' : physical w = v := hw
  refine ⟨physical (T w),?_,?_⟩
  · rw [physical.norm_map,T.norm_map,← physical.norm_map w,hw']
    exact hv
  · have hh := ht.2 w
    rw [hw'] at hh
    filter_upwards [hh,hp _ hf,ht.2 u] with ξ h₁ h₂ h₃
    rw [h₁,h₂,h₃,dilated_weight he]
    ring

theorem recover_order (hh : 0 < h) (ht : DilationOn T h)
    (hs : DilationOn T.symm h⁻¹) (hp : NullPull h⁻¹) (hq : NullPull h)
    {j : ℕ} (ha : preservesOrder 1 j (conjugate T A) D) :
    preservesOrder h j A D := by
  intro u r hu
  have he : h*h⁻¹ = 1 := mul_inv_cancel₀ hh.ne'
  have hu' := dilated_mass ht hp he hu
  have hv := ha _ _ hu'
  have ha' : conjugate T A (T u) = T (A u) := by
    change T (A (T.symm (T u))) = _
    rw [T.symm_apply_apply]
  rw [ha'] at hv
  have hp' : NullPull (h⁻¹)⁻¹ := by rwa [inv_inv]
  have he' : (1:ℝ)*(h⁻¹)⁻¹ = h := by rw [inv_inv,one_mul]
  have hz := dilated_mass hs hp' he' hv
  rwa [T.symm_apply_apply] at hz

#print axioms dilated_multiplication
#print axioms dilated_weight
#print axioms dilated_mass
#print axioms recover_order

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
