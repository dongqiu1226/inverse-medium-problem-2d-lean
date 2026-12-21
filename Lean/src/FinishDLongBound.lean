import FinishDLongKernel

/-! The cell argument for the L² bound uses only smoothness and
the outer support constraint. This includes the paper's smaller
plateau, identically one near the closed disk of radius 5/4. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set MeasureTheory Filter
open scoped Real Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Nontrapping.EscapeGraph (integralRep)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (ClassAt)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (Pure near)
open Helmholtz.Concentration.Virial (C1Close)
open Helmholtz.Concentration.Shortening.Rounding (Fn)
open Helmholtz.WFA3 (LocalShort)
open Causal (MediumAt)

variable {Y₀ : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {a b S₀ T A d₀ k₀ : ℝ} {B B' E E' : Symbol}
    {w f : Fn} {Z : Set Phase} {τ d γ s t₀ c u J ε : ℝ} {z p q : Phase}
    {l : Plane → ℝ} {P₀ : ℝ → LongChain.Op}

variable (S : Stage w f Z 2 τ T d γ s m n χ «ω» α B B' z)
include S

theorem Stage.bounded_support (pair : BilinearPlancherel)
    (P : Physics Y₀ G D S₀ k₀ A d₀) (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d₀) (O : MediumAt G U n d₀)
    (X : Exit m χ «ω» S₀ T) (Y : Exit n χ «ω» S₀ T) (hr : 5 ≤ S₀)
    (hReady : Ready 2 T c u J w d s ε)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w ε)
    (hm : Early.Range m c u J) (hn : Early.Range n c u J)
    (hB : Causal.Fits S₀ B) (hB' : Causal.Fits S₀ B')
    (hE : Pure E) (hE' : Pure E')
    (hdiag : ∀ C : ℝ, 0 ≤ C → DiagonalEstimate m n B B' χ «ω» a b C)
    (loc : LocalShort m n χ B B' t₀) (hl : ContDiff ℝ ∞ l)
    (hsupp : ∀ x, 2 ≤ ‖x‖ → l x = 0)
    (hz : shortWeight «ω» α 0 = 1) (ht : ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*π*t₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ‖lateOp m n B B' E E' χ «ω» α l h‖ ≤ K := by
  have he := trim_pure hl hE
  have hf := trim_pure hl hE'
  obtain ⟨L,hL⟩ := cells he (trim_inside hsupp E) S.win.small
  obtain ⟨F,hF⟩ := cells hf (trim_inside hsupp E') S.win.small
  choose C hC hc using fun ij : Fin L.size × Fin F.size =>
    S.cell_bound pair P H M O X Y hr hReady hclose hm hn hB hB'
      (L.pure ij.1) (F.pure ij.2) (hL ij.1) (hF ij.2)
      (L.close ij.1) (F.close ij.2) hdiag loc hz ht
  have hsum := op_sum M.motion.smooth O.motion.smooth S.profile S.left S.right he hf L F
    S.time.smooth_weight S.time.ends
  refine ⟨(∑ i, C i)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => (hC i).le) zero_lt_one,?_⟩
  filter_upwards [hsum,eventually_all.mpr hc] with h hs hu
  change ‖partOp m n B B' (trim l E) (trim l E') χ (longWeight «ω» α) h‖ ≤ _
  rw [hs]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hu i).trans
    (le_add_of_nonneg_right zero_le_one))

end Helmholtz.Nontrapping.ShellGain.Late
end
