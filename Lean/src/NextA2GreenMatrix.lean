import NextA1Nesting
import Helmholtz.P1S4DTruncate
import HourDPhysicalWindow

/-! Two-sided localization inside the observation disk. The adjoint
of the left cutoff need not preserve the disk. Split off its tail by
duality *before* using the estimate for initial data supported in S. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Real Topology InnerProduct ComplexConjugate
open Helmholtz.WaveWindow.FirstWave.CommonDisk (mem_ball)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Actual (Pure fixedOp fixedRow)
open Helmholtz.P1S4Test (cutoff_uniform)
open Helmholtz.ShortSymbol (Symbol)

variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {B : Symbol} {T S h : ℝ}

def sandwichWave (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (B : Symbol) (h t : ℝ) :=
  tested (fixedOp B h) (P1S4Resolvent.operator m χ h t) (fixedOp B h)

theorem sandwich_kernel (hB : Pure B) (hh : 0 < h) :
    KernelOf (fieldKernel m B B χ h) (sandwichWave m χ B h) := by
  let D := fixedOp B h
  let u := fixedRow B h
  have hd := hB.realizes hh
  intro t f
  let A := P1S4Resolvent.operator m χ h t
  filter_upwards [hd.acts (A (adjoint D f))] with x hx
  have he := P1S4Embed.integrand hd A u x f
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (D (adjoint A (u x))) f).congr he,?_⟩
  change fixedOp B h (A (adjoint D f)) x = _
  rw [hx,← adjoint_inner_left A,adjoint_inner_right D,L2.inner_def]
  exact integral_congr_ae he

theorem disk_spill (hB : Pure B) (hs : 4 ≤ S) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ h > 0, ∀ g : Signal, Inside 3 g →
      ‖adjoint (fixedOp B h) g - restrictDisk S (adjoint (fixedOp B h) g)‖ ≤ L*h*‖g‖ := by
  obtain ⟨L,hL,he⟩ := disk_leak hB hs 1
  refine ⟨L,hL,?_⟩
  intro h hh g hg
  let D := fixedOp B h
  let v := adjoint D g - restrictDisk S (adjoint D g)
  change ‖v‖ ≤ _
  by_cases hz : v = 0
  · rw [hz,norm_zero]; positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  have hi : inner ℂ v v = inner ℂ g (restrictDisk 3 (D v - D (restrictDisk S v))) := by
    conv_rhs =>
      rw [hg.test,inner_sub_right,← adjoint_inner_left D v g,
        ← adjoint_inner_left D (restrictDisk S v) g,← disk_duality,← inner_sub_left]
  calc
    _ = ‖inner ℂ v v‖ := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    _ ≤ ‖g‖*(L*h^1*‖v‖) := by
      rw [hi]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (he h hh v) (norm_nonneg _))
    _ = _ := by ring

theorem wave_error (H : Profile χ) (hB : Pure B) (hs : 4 ≤ S)
    (loc : Localization m χ T S B) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ∀ g f : Signal, Inside 3 g → Inside 3 f →
      ‖inner ℂ g (P1S4Resolvent.operator m χ h t f - sandwichWave m χ B h t f)‖
        ≤ J*h*‖g‖*‖f‖ := by
  obtain ⟨K,hK,hk⟩ := cutoff_uniform hB.cutoff
  obtain ⟨L,hL,hl⟩ := disk_spill hB hs
  obtain ⟨D,hD,hd⟩ := loc 1
  obtain ⟨R,hR,hr⟩ := ShellGain.Early.defect_uniform (m:=m) hB H
  refine ⟨D+D*K+R*L,by positivity,?_⟩
  filter_upwards [hk,hd,hr,self_mem_nhdsWithin] with h hk hd hr hh t ht g f hg hf
  have hp : 0 < h := hh
  let A := P1S4Resolvent.operator m χ h t
  let Z := P1S4Resolvent.operator m χ h (-t)
  let Y := fixedOp B h
  let u := adjoint Y g
  let w := restrictDisk S u
  have hz : adjoint A = Z := by
    simpa [A,Z,P1S4Resolvent.operator] using
      P1S4Local.wave_adjoint (P1S4Resolvent.resolvent (m h) h) χ h (-t)
  have hY : ‖adjoint Y‖ ≤ K := by rwa [adjoint.norm_map]
  have hw : ‖w‖ ≤ K*‖g‖ := (norm_restrict S u).trans
    (((adjoint Y).le_opNorm g).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _)))
  have h₁ : ‖(1-Y) (A f)‖ ≤ D*h*‖f‖ := by
    have hf' : Inside S f := by
      filter_upwards [hf] with x hx hn
      exact hx (fun hz => hn (mem_ball.mpr (by linarith [mem_ball.mp hz])))
    simpa using hd t ht f hf'
  have h₂ : ‖(1-Y) (Z u)‖ ≤ D*h*(K*‖g‖)+R*(L*h*‖g‖) := by
    have ht' : |-t| ≤ T := by simpa using ht
    have h₃ : ‖(1-Y) (Z w)‖ ≤ D*h*‖w‖ := by simpa using hd (-t) ht' w (disk_restrict S u)
    have h₄ : ‖(1-Y) (Z (u-w))‖ ≤ R*‖u-w‖ := hr (-t) (u-w)
    have he : (1-Y) (Z u) = (1-Y) (Z w) + (1-Y) (Z (u-w)) := by
      rw [map_sub,map_sub];abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      (h₃.trans (mul_le_mul_of_nonneg_left hw (by positivity)))
      (h₄.trans (mul_le_mul_of_nonneg_left (hl h hp g hg) hR.le)))
  have he : inner ℂ g (A f - Y (A (adjoint Y f))) =
      inner ℂ g ((1-Y) (A f)) + inner ℂ ((1-Y) (Z u)) f := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      inner_sub_right,inner_sub_left,← adjoint_inner_left Y _ g,← adjoint_inner_left A,
      hz,← adjoint_inner_right Y]
    unfold u
    abel
  change ‖inner ℂ g (A f - Y (A (adjoint Y f)))‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))).trans_eq
    (by ring))

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
