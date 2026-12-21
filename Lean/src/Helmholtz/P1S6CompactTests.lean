import Helmholtz.P1S6SmoothDisk
import Helmholtz.P1S6Pointwise

/-! Lemma 6.3, lines 2513–2555. Class C. A single fixed bump has dense multiplication range. Products with smooth restrictions suffice, and all jets vanish at the physical boundary. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

def taper := pointwise area collarValue

theorem taper_dense : DenseRange taper := by
  have hs : taper† = taper := pointwise_symm area _ (fun _ => Complex.conj_ofReal _)
  have hk : taper.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change taper v = 0 at hv
    change v = 0
    apply Lp.ext
    have he := pointwise_ae area collarValue v
    change (taper v : Disk → ℂ) =ᵐ[area] _ at he
    rw [hv] at he
    filter_upwards [he,positive_collar,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=area)] with y hy hz hw
    rw [hw] at hy ⊢
    exact (mul_eq_zero.mp hy.symm).resolve_left hz
  apply dense_iff_closure_eq.mpr
  change (taper.range.topologicalClosure : Set (Waves area)) = univ
  rw [← Submodule.orthogonal_orthogonal_eq_closure,orthogonal_range,hs,hk,
    Submodule.bot_orthogonal_eq_top, Submodule.top_coe]

abbrev CompactTest := {f : C(ℂ,ℂ) // ContDiff ℝ ∞ f ∧ ∀ z, 4 < ‖z‖ → f z = 0}

def insertTest (f : CompactTest) := embed area (f.val.comp coordinates)

def truncated (f : SmoothPlane) : CompactTest :=
  ⟨⟨fun z => (collar z : ℂ) * f.val z, (Complex.continuous_ofReal.comp
    collar.continuous).mul f.val.continuous⟩,
    (Complex.ofRealCLM.contDiff.comp collar.contDiff).mul f.property,by
      intro z hz
      change (collar z : ℂ) * f.val z = 0
      rw [collar.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le),
        Complex.ofReal_zero,zero_mul]⟩

theorem test_dense : DenseRange insertTest := by
  have hd := taper_dense.comp smooth_dense taper.continuous
  apply hd.mono
  rintro _ ⟨f,rfl⟩
  refine ⟨truncated f,?_⟩
  rw [Function.comp_apply,projectSmooth,taper,pointwise_embed]
  rfl

#print axioms taper_dense
#print axioms test_dense
end Helmholtz.Instability.P1HS

