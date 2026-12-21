import NextA1Window
import NextA1Nesting
import NextA3Kernel
import HourPacketCut

/-!
The compact approximation is applied to the *output packet*, before
time reversal. On the input side the left-quantized cutoff gives the
correct conjugate by the adjoint identity. Testing against an arbitrary
signal avoids choosing representatives depending on the time variable.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open LongChain (Op)

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ComplexConjugate Real InnerProduct
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (Pure fixedRow fixedOp core twist paired tau Decodes core_freezing)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Resolvent (operator resolvent)
open Helmholtz.Interfaces (Smoothing)

variable {S T h C : ℝ} {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ}
    {l : Plane → ℝ} {B b L : Symbol} {σ : ℝ → ℝ}

theorem packet_defect (H : Profile χ) (hb : Pure b) (hB : Pure B)
    (hs : ∀ x ∈ footprint b, ‖x‖+1 ≤ S) (hw : Localization m χ T S B) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → ∀ x,
      ‖(1-fixedOp B h) (operator m χ h t (fixedRow b h x))‖ ≤ D*h^n := by
  obtain ⟨D,hD,hd⟩ := hw (n+1)
  obtain ⟨M,hM,hm⟩ := defect_uniform (m:=m) hB H
  obtain ⟨K,hK,hk⟩ := compact_tail hb hs n
  obtain ⟨A,hA,ha⟩ := hb.row_norm
  refine ⟨D*A+M*K,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hd,hm] with s h₀ hd hm t ht x
  have hh : 0 < s := h₀
  let u := fixedRow b s x
  let v := compactRow S b s x
  let F := fun f : Signal => (1-fixedOp B s) (operator m χ s t f)
  have he : F u = F v + F (u-v) := by
    unfold F
    rw [map_sub,map_sub]
    abel
  change ‖F u‖ ≤ _
  rw [he]
  have hv : ‖v‖ ≤ A/s := (compact_norm S b s x).trans (ha s hh x)
  refine (norm_add_le _ _).trans ((add_le_add ((hd t ht v (compact_inside S b s x)).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))) ((hm t (u-v)).trans
      (mul_le_mul_of_nonneg_left (hk s hh x) hM.le))).trans_eq ?_)
  rw [pow_succ]
  field_simp
  <;> ring

theorem multiply_signal {g : Plane → ℂ} (hg : Continuous g) (hc : 0 ≤ C)
    (hm : ∀ y, ‖g y‖ ≤ C) (v : Signal) :
    ∃ w : Signal, (∀ᵐ y : Plane, w y = g y * v y) ∧ ‖w‖ ≤ C*‖v‖ := by
  have hf : MemLp (fun y => g y * v y) 2 volume := by
    refine ((Lp.memLp v).const_mul (C:ℂ)).mono
      (hg.aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (hm y) (norm_nonneg _)
  refine ⟨_,hf.coeFn_toLp,?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy,norm_mul]
  exact mul_le_mul_of_nonneg_right (hm y) (norm_nonneg _)

def Tested (K : Plane → ℂ) (C : ℝ) : Prop :=
  ∀ f : Signal, Integrable (fun y => K y * f y) ∧ ‖∫ y, K y * f y‖ ≤ C*‖f‖

theorem paired_test (hb : Pure b) (hB : Pure B) (hL : Pure L)
    (hl : plateau l (3/2) 2) (hh : 0 < h)
    (he : ∀ y : Plane, ‖y‖ ≤ 2 → fixedRow L h y = fixedRow B h y)
    (hk : Decodes b χ (resolvent (m h) h) h (core m b χ h))
    (x : Plane) (t : ℝ) (σ : ℝ → ℝ)
    (hu : ‖(1-fixedOp B h) (operator m χ h (-h*tau (σ t)) (fixedRow b h x))‖ ≤ C) :
    Tested (fun y => twist σ (fun z => (l z:ℂ)) (core m b χ) h x y t -
      paired m b (trim l L) χ σ h x y t) (h^2*C) := by
  intro f
  obtain ⟨g,hg,hg'⟩ := multiply_signal (Complex.continuous_ofReal.comp hl.1.continuous)
    zero_le_one (fun y => by
      rw [Function.comp_apply,Complex.norm_real,Real.norm_of_nonneg (hl.2.1 y).1]
      exact (hl.2.1 y).2) f
  rw [one_mul] at hg'
  let u := operator m χ h (-h*tau (σ t)) (fixedRow b h x)
  let v := fixedOp B h u
  have ha (w : Signal) : inner ℂ (fixedRow b h x) (operator m χ h (h*tau (σ t)) w) =
      inner ℂ u w := by
    rw [← adjoint_inner_left,P1S4Resolvent.operator,P1S4Actual.adjoint]
    rfl
  let F := fun y => core m b χ h x y (σ t) * g y
  let G := fun y => (h:ℂ)^2 * inner ℂ (v y) (g y)
  have hi : Integrable F := (hk x (σ t) g).1
  have hj : Integrable G := (L2.integrable_inner (𝕜:=ℂ) v g).const_mul _
  have heF : (∫ y, F y) = (h:ℂ)^2 * inner ℂ u g := by
    rw [← ha g,hb.pairs hh]
    exact (hk x (σ t) g).2
  have heG : (∫ y, G y) = (h:ℂ)^2 * inner ℂ v g := by
    rw [L2.inner_def,← integral_const_mul]
  have hr : (fun y => F y - G y) =ᵐ[volume] (fun y =>
      (twist σ (fun z => (l z:ℂ)) (core m b χ) h x y t -
        paired m b (trim l L) χ σ h x y t) * f y) := by
    filter_upwards [hg,(hB.realizes hh).acts u] with y hy hB'
    change v y = _ at hB'
    change g y = (l y:ℂ)*f y at hy
    simp only [F,G,twist,P1S4Actual.paired,ha,Late.trim_row hl.1 hL hh,inner_smul_right,
      hy,RCLike.inner_apply,hB']
    by_cases h₂ : ‖y‖ ≤ 2
    · rw [he y h₂,inner_conj_symm]
      ring
    rw [hl.2.2.2.2 y (le_of_not_ge h₂)]
    simp
  refine ⟨(hi.sub hj).congr hr,?_⟩
  rw [← integral_congr_ae hr,integral_sub hi hj,heF,heG,← mul_sub,← inner_sub_left,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hh.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul (show ‖u-v‖ ≤ C from hu) hg' (norm_nonneg _)
      ((norm_nonneg _).trans hu))) (sq_nonneg _)

theorem row_gain (hm : Smoothing m) (H : Profile χ) (hb : Pure b) (hL : Pure L)
    (hs : ∀ x ∈ footprint b, ‖x‖+1 ≤ S)
    (hl : plateau l (3/2) 2) (hw : Broad m χ T S L) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (σ : ℝ → ℝ) (t : ℝ),
      |h*tau (σ t)| ≤ T → ∀ x,
      Tested (fun y => twist σ (fun z => (l z:ℂ)) (core m b χ) h x y t -
        paired m b (trim l L) χ σ h x y t) (h^2*(D*h^n)) := by
  obtain ⟨B,hB,hb',he⟩ := hw
  obtain ⟨D,hD,hd⟩ := packet_defect H hb hB hs hb' n
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,self_mem_nhdsWithin,(core_freezing hm H hb).1]
    with s hd hh hk σ t ht x
  exact paired_test hb hB hL hl hh (he s hh) hk.2 x t σ
    (hd _ (by rw [neg_mul,abs_neg];exact ht) x)

end Helmholtz.Nontrapping.ShellGain.Early
end
