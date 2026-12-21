import Helmholtz.P1S4IntegralOp
import Helmholtz.P1S4Parametric

/-! Lemma 4.4, C. Construct the left quantization with its
right multiplier from the compact physical kernel. The resulting
operator is evaluated on general L² inputs, not just test functions. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Quantize Helmholtz.P1S4Mode Helmholtz.P1S4Short
open scoped Real Classical
namespace Helmholtz.P1S4Actual

variable {a : Symbol} {h : ℝ} {L : Plane → ℂ}

theorem multiply (hl : Continuous L) (hk : HasCompactSupport L) (f : State) :
    ∃ g : State, (∀ᵐ y ∂volume, g y = L y * f y) ∧ Integrable (⇑g) := by
  obtain ⟨C,hC,hc⟩ := bounded_cutoff hk hl
  have hm : MemLp (fun y => L y*f y) 2 volume := by
    refine ((Lp.memLp f).const_mul (C:ℂ)).mono
      (hl.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hC.le]
    exact mul_le_mul_of_nonneg_right (hc y) (norm_nonneg _)
  refine ⟨hm.toLp _,hm.coeFn_toLp,?_⟩
  have hi : MemLp L 2 volume := hl.memLp_of_hasCompactSupport hk
  exact (hi.integrable_mul (Lp.memLp f)).congr hm.coeFn_toLp.symm

theorem quantize (hh : 0 < h) (ha : Continuous (Function.uncurry a))
    (hk : HasCompactSupport (Function.uncurry a)) (hl : Continuous L)
    (hs : HasCompactSupport L) : ∃ Q : Op, Quantized a h L Q := by
  obtain ⟨Q,hQ⟩ := exists_op (kernel_continuous ha hk hl h) (kernel_compact hk hs h)
  refine ⟨Q,?_⟩
  intro f
  obtain ⟨g,hg,hi⟩ := multiply hl hs f
  refine ⟨g,hg,?_⟩
  filter_upwards [hQ f] with x hx
  have hu : Integrable (fun ξ => (a x ξ:ℂ)) := by
    have hc : Continuous (fun ξ => (a x ξ:ℂ)) :=
      Complex.continuous_ofReal.comp (ha.comp (show Continuous
        (fun ξ : Plane => (x,ξ)) by fun_prop))
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hk.isCompact.image continuous_snd)
    intro ξ hξ
    exact ⟨(x,ξ),subset_tsupport _ (show a x ξ ≠ 0 by exact_mod_cast
      (show (a x ξ:ℂ) ≠ 0 from hξ)),rfl⟩
  have hai : Integrable (scaled a h x) :=
    hu.comp_smul (show 2*π*h ≠ 0 by positivity)
  rw [hx.2,(P1S4Mode.physical x hai g hi).2]
  apply integral_congr_ae
  filter_upwards [hg] with y hy
  rw [hy,← mul_assoc,row_kernel hh]

def quantization (L : Plane → ℂ) (h : ℝ) (a : Symbol) : Op :=
  if H : ∃ Q : Op, Quantized a h L Q then H.choose else 0

theorem principal_quantization {m n : ℝ → Plane → ℝ}
    {b d : Symbol} {χ : ℝ → ℝ} {l R c : ℝ}
    (hm : Smoothing m) (hn : Smoothing n) (hw : P1S4Regular.Cutoffs b d χ l R c)
    (hl : Continuous L) (hs : HasCompactSupport L) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Quantized (principal (m h) (n h) b d χ) h L
      (quantization L h (principal (m h) (n h) b d χ)) := by
  obtain ⟨_,_,hu,_,h₁⟩ := hm.1
  obtain ⟨_,_,hv,_,h₂⟩ := hn.1
  obtain ⟨K,hK,hzero⟩ := hw.compact
  filter_upwards [self_mem_nhdsWithin,h₁,h₂] with h hh h₃ h₄
  have hp (x) := hu.trans_le (h₃.2 x).1
  have hr (x) := hv.trans_le (h₄.2 x).1
  have hc := P1S4Representation.continuous_symbol hw h₃.1.continuous h₄.1.continuous hp hr
  have hk : HasCompactSupport (Function.uncurry (principal (m h) (n h) b d χ)) := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    rintro ⟨x,ξ⟩ hz
    by_contra he
    exact hz (hzero _ _ _ _ he)
  have hQ := quantize hh hc hk hl hs
  rw [quantization,dif_pos hQ]
  exact hQ.choose_spec

#print axioms multiply
#print axioms quantize
#print axioms principal_quantization
end Helmholtz.P1S4Actual
end
