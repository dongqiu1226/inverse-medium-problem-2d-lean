import UnifiedKernel
import FinishCrossSphereHS

/-! Class C. main.tex 139–165, 2281–2285 and 2506–2508.
An integral operator A on the arc-length space, S = I + α⁻¹ A.
Only the evaluation of the Hilbert–Schmidt norm uses a basis. -/
noncomputable section
namespace Helmholtz.Main.Angular
open Set MeasureTheory
open scoped Real
open Helmholtz.Data
open Helmholtz.Instability.P1HS
open Helmholtz.Instability.P1HS.Cone.Manuscript (hsSize transfer_energy)
open Helmholtz.Simple.Diff.Regularization (differentiableMedia)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 2600000

abbrev Operator := Waves arc →L[ℂ] Waves arc

def far (A : Kernel Angle) : Operator := herglotz arc (row arc A)

def scatteringMatrix (K : KernelFamily) (m : Material) (k : Frequency) : Operator :=
  1 + (alpha k.val)⁻¹ • far (K m k)

variable {F G : Forward} {K L : KernelFamily} {ι : Type}
    (b : HilbertBasis ι ℂ (Waves arc))

theorem far_apply (A : Kernel Angle) (g : Waves arc) :
    (far A g : Angle → ℂ) =ᵐ[arc] fun x => ∫ y, A x y * g y ∂arc := by
  filter_upwards [embed_ae arc (response arc A g)] with x hx
  exact hx.trans (response_eq arc A g x)

theorem far_lift [Countable ι] (A : Kernel Angle) :
    includeHS b (kernelMap arc b A) = far A :=
  identify arc b (far_apply A)

theorem alpha_nonzero (k : Frequency) : alpha k.val ≠ 0 := by
  have hk : 0 < k.val := k.property
  intro h
  have ha := alpha_abs hk
  rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ha
  exact (show (0:ℝ) < 2*π/k.val by positivity).ne ha

/-- No canonical choice of a pointwise representative is assumed. -/
theorem Reads.operator_eq (h : Reads F K) (m : Material) (k : Frequency)
    {A : Kernel Angle} (ha : ∀ᵐ z ∂arcPair, F m.val k.val z = A (az z.1) (az z.2)) :
    far (K m k) = far A := by
  obtain ⟨w,hw,⟨e⟩⟩ := arc_basis
  letI : Countable w := hw
  have hz := mismatch_hs e F m.val m.val k.val _ _ (h m k) ha
  simp only [mismatch,sub_self,norm_zero] at hz
  have he := sub_eq_zero.mp (norm_eq_zero.mp hz.symm)
  rw [← far_lift e,← far_lift e A,he]

theorem Reads.independent (h : Reads F K) (p : Paper F) (h' : Reads G L)
    (g : Acoustic.ForwardProblem differentiableMedia G) (m : Material) (k : Frequency) :
    scatteringMatrix K m k = scatteringMatrix L m k := by
  have he := h' m k
  rw [← p.reading m.property g m.property k.property] at he
  rw [scatteringMatrix,scatteringMatrix,h.operator_eq m k he]

/-- The column series converges and its value is fixed by the measured
two-angle L² error, even if the basis is chosen after the two media. -/
theorem Reads.hs_error (h : Reads F K) (m n : Material) (k : Frequency) :
    let Δ := scatteringMatrix K m k - scatteringMatrix K n k
    HasSum (fun j => ‖Δ (b j)‖^2) ((hsSize b Δ)^2) ∧
    mismatch F m.val n.val k.val = ‖alpha k.val‖ * hsSize b Δ := by
  letI : Countable ι := basis_countable b
  let V := kernelMap arc b (K m k) - kernelMap arc b (K n k)
  let Δ := scatteringMatrix K m k - scatteringMatrix K n k
  have eq : includeHS b ((alpha k.val)⁻¹ • V) = Δ := by
    dsimp only [Δ,V,scatteringMatrix]
    rw [include_smul,map_sub,far_lift,far_lift,add_sub_add_left_eq_sub,smul_sub]
  have h₁ := transfer_energy b b eq
  change HasSum (fun j => ‖Δ (b j)‖^2) ((hsSize b Δ)^2) ∧
    mismatch F m.val n.val k.val = ‖alpha k.val‖ * hsSize b Δ
  rw [h₁.2.1]
  refine ⟨h₁.1,?_⟩
  rw [mismatch_hs b F m.val n.val k.val _ _ (h m k) (h n k),← norm_smul,
    smul_inv_smul₀ (alpha_nonzero k)] <;> rfl

#print axioms far_apply
#print axioms far_lift
#print axioms alpha_nonzero
#print axioms Reads.operator_eq
#print axioms Reads.independent
#print axioms Reads.hs_error
end Helmholtz.Main.Angular
end
