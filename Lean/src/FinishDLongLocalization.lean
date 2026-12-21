import FinishDLongLeak

/-! A fixed pair of finite partitions suffices at every order.
The additional power from the time factor absorbs the constants. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open MeasureTheory Set Filter LongChain
open scoped Real Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (trim)
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Concentration.Shortening.Rounding (Fn)

variable {m n : ℝ → Plane → ℝ} {b b' e e' : Symbol} {χ «ω» α : ℝ → ℝ}
  {f w : Fn} {Z : Set Phase} {ρ γ τ T s d : ℝ} {z : Phase} {P : ℝ → Op}
  {l : Plane → ℝ}

theorem Stage.localize_order (S : Stage w f Z ρ τ T d γ s m n χ «ω» α b b' z) (k : ℕ)
    (he : Pure e) (he' : Pure e') (hl : ContDiff ℝ ∞ l) (hρ : ∀ x, ρ ≤ ‖x‖ → l x = 0)
    (hP : Pad P d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      let L := lateOp m n b b' e e' χ «ω» α l h
      ‖L - L.comp (P h)‖ ≤ C*h^(k+1) := by
  have hb := trim_pure hl he
  have hb' := trim_pure hl he'
  obtain ⟨E,hE⟩ := cells hb (trim_inside hρ e) S.win.small
  obtain ⟨F,hF⟩ := cells hb' (trim_inside hρ e') S.win.small
  choose C hC hc using fun ij : Fin E.size × Fin F.size =>
    S.cell_order k (E.pure ij.1) (F.pure ij.2) (hE ij.1) (hF ij.2)
      (E.close ij.1) (F.close ij.2) hP
  obtain ⟨M⟩ := S.first
  obtain ⟨N⟩ := S.second
  have hsum := op_sum M.smooth N.smooth S.profile S.left S.right hb hb' E F
    S.time.smooth_weight S.time.ends
  refine ⟨(∑ i, C i)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => (hC i).le) zero_lt_one,?_⟩
  filter_upwards [hsum,eventually_all.mpr hc,self_mem_nhdsWithin] with h hs hu hh
  exact (sum_leak (P:=P h) (C:=C) (h:=h^(k+1)) hs hu).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg (show 0 < h from hh).le _))

theorem Stage.rapid_annulus (S : Stage w f Z ρ τ T d γ s m n χ «ω» α b b' z)
    (he : Pure e) (he' : Pure e') (hl : ContDiff ℝ ∞ l) (hρ : ∀ x, ρ ≤ ‖x‖ → l x = 0)
    (hP : Pad P d) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      let L := lateOp m n b b' e e' χ «ω» α l h
      ‖L - L.comp (P h)‖ ≤ h^k := by
  obtain ⟨C,hC,hx⟩ := S.localize_order k he he' hl hρ hP
  filter_upwards [hx,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (inv_pos.mpr hC))] with h ht hh hu
  have hp : 0 < h := hh
  have h₂ : C*h ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hC,one_div]
    exact (show h < C⁻¹ from hu).le
  refine ht.trans ?_
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h₂

#print axioms Stage.rapid_annulus

end Helmholtz.Nontrapping.ShellGain.Late
end
