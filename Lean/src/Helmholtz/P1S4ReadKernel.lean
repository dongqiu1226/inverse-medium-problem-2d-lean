import Helmholtz.P1S4ReadModel
import Helmholtz.P1S4ActualKernel

/-! Lemma 4.2, C. Continuous kernels from rows that need
only be continuous. In particular a single resolvent at each
endpoint suffices in dimension two. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Embed
open scoped Real ComplexConjugate InnerProduct
namespace Helmholtz.P1S4Resolvent

variable {K : Op} {u : Plane → State} {D : ℝ}

theorem Read.continuous_kernel (hu : Read K u D) (A : Op) : Continuous (kernel A u u) :=
  (hu.continuous.comp continuous_fst).inner (𝕜:=ℂ)
    (A.continuous.comp (hu.continuous.comp continuous_snd))

theorem Read.represents (hu : Read K u D) (A : Op) :
    Represents (K * A * K†) (kernel A u u) := by
  intro f _
  filter_upwards [hu.acts (A ((K†) f))] with x hx
  have he : (fun y => inner ℂ (K ((A†) (u x)) y) (f y)) =ᵐ[volume]
      (fun y => kernel A u u (x,y) * f y) := by
    filter_upwards [hu.acts ((A†) (u x))] with y hy
    rw [hy,RCLike.inner_apply,inner_conj_symm,adjoint_inner_left,mul_comm]
    rfl
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (K ((A†) (u x))) f).congr he,?_⟩
  change K (A ((K†) f)) x = _
  rw [hx,← adjoint_inner_left A,adjoint_inner_right K,L2.inner_def]
  exact integral_congr_ae he

theorem Read.bound_kernel (hu : Read K u D) (A : Op) (p : Pair) :
    ‖kernel A u u p‖ ≤ ‖A‖ * D^2 := by
  have hd := (norm_nonneg _).trans (hu.bound p.1)
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hu.bound p.1)
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu.bound p.2) (norm_nonneg _)))
    (norm_nonneg _) hd).trans_eq (by ring))

#print axioms Read.continuous_kernel
#print axioms Read.represents
#print axioms Read.bound_kernel
end Helmholtz.P1S4Resolvent
end
