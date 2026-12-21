import NextA3Leak

/-! Reassemble all cells with no h-dependent number of summands.
The expression on the left is the actual operator composed on the
right by one fixed annular multiplier. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open MeasureTheory Set Filter LongChain
open scoped Real Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (trim)
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Concentration.Shortening.Rounding (Fn)

theorem sum_leak {ι : Type*} [Fintype ι] {P L : Op} {U : ι → Op}
    {C : ι → ℝ} {h : ℝ} (hs : L = ∑ i, U i)
    (hp : ∀ i, ‖U i - (U i).comp P‖ ≤ C i*h) :
    ‖L - L.comp P‖ ≤ (∑ i, C i)*h := by
  have he : L - L.comp P = ∑ i, (U i - (U i).comp P) := by
    rw [hs,Finset.sum_sub_distrib]
    congr 1
    apply ContinuousLinearMap.ext
    intro f
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply]
  rw [he,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hp i))

variable {m n : ℝ → Plane → ℝ} {b b' e e' : Symbol} {χ «ω» α : ℝ → ℝ}
  {f w : Fn} {Z : Set Phase} {ρ γ τ T s d : ℝ} {z : Phase} {P : ℝ → Op}
  {l : Plane → ℝ}

theorem Stage.localize (S : Stage w f Z ρ τ T d γ s m n χ «ω» α b b' z)
    (he : Pure e) (he' : Pure e') (hl : ContDiff ℝ ∞ l) (hρ : ∀ x, ρ ≤ ‖x‖ → l x = 0)
    (hP : Pad P d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      let L := lateOp m n b b' e e' χ «ω» α l h
      ‖L - L.comp (P h)‖ ≤ C*h := by
  have hb := trim_pure hl he
  have hb' := trim_pure hl he'
  obtain ⟨E,hE⟩ := cells hb (trim_inside hρ e) S.win.small
  obtain ⟨F,hF⟩ := cells hb' (trim_inside hρ e') S.win.small
  choose C hC hc using fun ij : Fin E.size × Fin F.size =>
    S.cell_leak (E.pure ij.1) (F.pure ij.2) (hE ij.1) (hF ij.2)
      (E.close ij.1) (F.close ij.2) hP
  obtain ⟨M⟩ := S.first
  obtain ⟨N⟩ := S.second
  have hsum := op_sum M.smooth N.smooth S.profile S.left S.right hb hb' E F
    S.time.smooth_weight S.time.ends
  refine ⟨(∑ i, C i)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => (hC i).le) zero_lt_one,?_⟩
  filter_upwards [hsum,eventually_all.mpr hc,self_mem_nhdsWithin] with h hs hu hh
  exact (sum_leak (P:=P h) (C:=C) (h:=h) hs hu).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (show 0 < h from hh).le)

end Helmholtz.Nontrapping.ShellGain.Late
end
