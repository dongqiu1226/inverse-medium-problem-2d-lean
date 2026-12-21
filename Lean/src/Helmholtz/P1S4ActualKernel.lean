import Helmholtz.P1S4Riesz
import Helmholtz.P1S4MeanLimit

/-! Lemma 4.2, lines 895–898, C. The pairing of the Riesz
rows is the unique continuous integral kernel of B A D†. We
derive the a.e. identity before using continuity to identify all
pointwise values. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mean
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.P1S4Embed

def kernel (A : Op) (u v : Plane → State) (z : Pair) := inner ℂ (u z.1) (A (v z.2))

variable {B D : Op} {u v : Plane → State}

theorem smooth_kernel (hb : Realization B u) (hd : Realization D v) (A : Op) :
    ContDiff ℝ ∞ (kernel A u v) := by
  exact (hb.smooth.comp contDiff_fst).inner ℂ
    ((A.restrictScalars ℝ).contDiff.comp (hd.smooth.comp contDiff_snd))

theorem integrand (hd : Realization D v) (A : Op) (u : Plane → State) (x : Plane) (f : State) :
    (fun y => inner ℂ (D ((A†) (u x)) y) (f y)) =ᵐ[volume]
      (fun y => kernel A u v (x,y) * f y) := by
  filter_upwards [hd.acts ((A†) (u x))] with y hy
  rw [hy,RCLike.inner_apply,inner_conj_symm,adjoint_inner_left,mul_comm]
  rfl

theorem actual (hb : Realization B u) (hd : Realization D v) (A : Op) :
    Represents (B ∘L A ∘L D†) (kernel A u v) := by
  intro f _
  filter_upwards [hb.acts (A ((D†) f))] with x hx
  have he := integrand hd A u x f
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (D ((A†) (u x))) f).congr he,?_⟩
  change B (A ((D†) f)) x = _
  rw [hx,← adjoint_inner_left A,adjoint_inner_right D,L2.inner_def]
  exact integral_congr_ae he

theorem identify (hb : Realization B u) (hd : Realization D v) {A : Op} {W : Pair → ℂ}
    (hc : Continuous W) (hW : Represents (B ∘L A ∘L D†) W) :
    W = kernel A u v := by
  ext z : 1
  exact tendsto_nhds_unique (sample_limit hc hW z)
    (sample_limit (smooth_kernel hb hd A).continuous (actual hb hd A) z)

#print axioms smooth_kernel
#print axioms integrand
#print axioms actual
#print axioms identify
end Helmholtz.P1S4Embed
end
