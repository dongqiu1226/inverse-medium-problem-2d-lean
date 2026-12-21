import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Helmholtz.P1S6AxisStrip

/-! Lemma 6.2, lines 2221–2237, 2391–2401. Class C. The exact strip profile determines the transverse force. Only the equality of coefficient values on an open strip is used. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))


open Filter Topology Real
variable {e d : E} {a b w l : ℝ}

structure Chart (e d : E) (a b w l : ℝ) : Prop where
  unit : ‖d‖ = 1
  basis : ∀ v : E, (inner ℝ e v)^2 + (inner ℝ d v)^2 = ‖v‖^2
  profile : ∀ z : E, InStrip e d z a b w → 1 + M.r z = 1/cosh (l*inner ℝ d z)^2

omit [FiniteDimensional ℝ E] in
theorem chart_force (hc : M.Chart e d a b w l) {z : E} (hz : InStrip e d z a b w) :
    fderiv ℝ M.r z d = -(2*l*sinh (l*inner ℝ d z))/cosh (l*inner ℝ d z)^3 := by
  let Z := fun t : ℝ => z + t • d
  have h₀ : Z 0 = z := by simp [Z]
  have hd : HasDerivAt Z d 0 := by
    simpa only [Z,one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add z
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), InStrip e d (Z t) a b w := by
    have h₁ : Continuous (fun t => inner ℝ e (Z t)) := by unfold Z;fun_prop
    have h₂ : Continuous (fun t => |inner ℝ d (Z t)|) := by unfold Z;fun_prop
    exact inter_mem (h₁.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by rw [h₀];exact hz.1)))
      (h₂.continuousAt.preimage_mem_nhds (gt_mem_nhds (by rw [h₀];exact hz.2)))
  have he : (fun t => 1 + M.r (Z t)) =ᶠ[𝓝 0]
      (fun t => 1 / cosh (l * inner ℝ d (Z t))^2) := hn.mono fun _ ht => hc.profile _ ht
  have hL := (((M.sr.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd).const_add 1)
  have hT : HasDerivAt (fun t => inner ℝ d (Z t)) 1 0 := by
    simpa only [real_inner_self_eq_norm_sq,hc.unit,one_pow,inner_zero_left,add_zero] using!
      HasDerivAt.inner ℝ (hasDerivAt_const (0:ℝ) d) hd
  have hR := (hasDerivAt_const (0:ℝ) (1:ℝ)).div (((hT.const_mul l).cosh).pow 2)
    (by exact pow_ne_zero _ (cosh_pos _).ne')
  have ht := hL.unique (hR.congr_of_eventuallyEq he)
  simp only [Pi.pow_apply,h₀,mul_one,one_mul,zero_mul,zero_sub,Nat.cast_ofNat,Nat.reduceSub,pow_one] at ht
  rw [ht]
  have hpos := (cosh_pos (l*inner ℝ d z)).ne'
  field_simp


#print axioms Chart
#print axioms chart_force
end Model
end Helmholtz.Instability.P1Flow

