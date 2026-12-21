import NextA3Cross

/-! §4.8, physical long branches. The finite incoming partition is
chosen after both wide symbols but before h. The active diagonal
bounds are combined by polarization of the two measured maps. -/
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

theorem Inside.fits (he : Inside 2 E) (hp : Pure E) (hr : 5 ≤ S₀) :
    Causal.Fits S₀ E := ⟨hp,fun x hx => by linarith [he x hx]⟩

variable (S : Stage w f Z 2 τ T d γ s m n χ «ω» α B B' z)
include S

theorem Stage.subtract_short
    (H : TimeGap.Band χ «ω» a b T) (M : MediumAt G U m d₀) (O : MediumAt G U n d₀)
    (he : Pure E) (he' : Pure E') (loc : LocalShort m n χ B B' t₀)
    (hz : shortWeight «ω» α 0 = 1) (ht : ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*π*t₀)
    {C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), ‖partOp m n B B' E E' χ (wholeWeight «ω») h‖ ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ‖partOp m n B B' E E' χ (longWeight «ω» α) h‖ ≤ K := by
  have ha : ContDiff ℝ 1 (shortWeight «ω» α) :=
    S.time.smooth.mul ((H.smooth.of_le (by simp)).pow 2)
  have hcut (t) (hn : shortWeight «ω» α t ≠ 0) : |t| ≤ T := by
    by_contra! h
    exact hn (by simp [shortWeight,H.stop t h.le])
  obtain ⟨L,hL,hl⟩ := local_short_operator M.motion.smooth O.motion.smooth H.profile
    S.left S.right he he' loc ha hz hcut ht
  refine ⟨C+L,by positivity,?_⟩
  filter_upwards [hb,hl,whole_action M O H S.left S.right he he',
    short_action M.motion.smooth O.motion.smooth S.profile S.left S.right he he'
      S.time.smooth_weight S.time.ends,
    mixed_joint M.motion.smooth S.left he H.profile,
    mixed_joint O.motion.smooth S.right he' H.profile] with h hb' hl' hw hv hw' hv'
  obtain ⟨Q,hQ,hq⟩ := hl'
  let F := partOp m n B B' E E' χ (wholeWeight «ω») h
  have hs : integralRep (F-Q) (partK m n B B' E E' χ (longWeight «ω» α) T h) := by
    have hsplit : partK m n B B' E E' χ (longWeight «ω» α) T h =
        (fun x y => partK m n B B' E E' χ (wholeWeight «ω») T h x y -
          partK m n B B' E E' χ (shortWeight «ω» α) T h x y) :=
      funext fun x => funext fun y =>
        (split_piece h T H.smooth.continuous S.time.smooth.continuous hw' hv' x y).symm
    rw [hsplit]
    exact subtract_kernel hw hQ
  have heq : partOp m n B B' E E' χ (longWeight «ω» α) h = F-Q := rep_unique hv hs
  rw [heq]
  exact (norm_sub_le F Q).trans (add_le_add hb' hq)

theorem Stage.cell_bound (pair : BilinearPlancherel)
    (P : Physics Y₀ G D S₀ k₀ A d₀) (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d₀) (O : MediumAt G U n d₀)
    (X : Exit m χ «ω» S₀ T) (Y : Exit n χ «ω» S₀ T) (hr : 5 ≤ S₀)
    (hReady : Ready 2 T c u J w d s ε)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w ε)
    (hm : Early.Range m c u J) (hn : Early.Range n c u J)
    (hB : Causal.Fits S₀ B) (hB' : Causal.Fits S₀ B')
    (hE : Pure E) (hE' : Pure E') (hρ : Inside 2 E) (hρ' : Inside 2 E')
    (hp : near E p s) (hq : near E' q s)
    (hdiag : ∀ C : ℝ, 0 ≤ C → DiagonalEstimate m n B B' χ «ω» a b C)
    (loc : LocalShort m n χ B B' t₀)
    (hz : shortWeight «ω» α 0 = 1) (ht : ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*π*t₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ‖partOp m n B B' E E' χ (longWeight «ω» α) h‖ ≤ K := by
  by_cases ha : Active f d γ B E E'
  · have hin := S.input_diagonal pair hReady hclose hm hn ha hE hE' hρ hp hq a b
    obtain ⟨C,hC,hc⟩ := cross_bound pair P H M O X Y hB hB' (hρ.fits hE hr)
      (hρ'.fits hE' hr) hdiag hin
    exact S.subtract_short H M O hE hE' loc hz ht hC hc
  obtain ⟨C,hC,hc⟩ := S.discard_op hE hE' hρ hρ' hp hq ha
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with h hh hu
  exact hh.trans (mul_le_of_le_one_right hC.le (le_of_lt hu))

theorem Stage.bounded (pair : BilinearPlancherel)
    (P : Physics Y₀ G D S₀ k₀ A d₀) (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d₀) (O : MediumAt G U n d₀)
    (X : Exit m χ «ω» S₀ T) (Y : Exit n χ «ω» S₀ T) (hr : 5 ≤ S₀)
    (hReady : Ready 2 T c u J w d s ε)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w ε)
    (hm : Early.Range m c u J) (hn : Early.Range n c u J)
    (hB : Causal.Fits S₀ B) (hB' : Causal.Fits S₀ B')
    (hE : Pure E) (hE' : Pure E')
    (hdiag : ∀ C : ℝ, 0 ≤ C → DiagonalEstimate m n B B' χ «ω» a b C)
    (loc : LocalShort m n χ B B' t₀) (hl : plateau l (7/4) 2)
    (hz : shortWeight «ω» α 0 = 1) (ht : ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*π*t₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ‖lateOp m n B B' E E' χ «ω» α l h‖ ≤ K := by
  have he := trim_pure hl.1 hE
  have hf := trim_pure hl.1 hE'
  obtain ⟨L,hL⟩ := cells he (trim_inside hl.2.2.2.2 E) S.win.small
  obtain ⟨F,hF⟩ := cells hf (trim_inside hl.2.2.2.2 E') S.win.small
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

theorem Stage.long_all (pair : BilinearPlancherel)
    (P : Physics Y₀ G D S₀ k₀ A d₀) (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d₀) (O : MediumAt G U n d₀)
    (X : Exit m χ «ω» S₀ T) (Y : Exit n χ «ω» S₀ T) (hr : 5 ≤ S₀)
    (hReady : Ready 2 T c u J w d s ε)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w ε)
    (hm : Early.Range m c u J) (hn : Early.Range n c u J)
    (hB : Causal.Fits S₀ B) (hB' : Causal.Fits S₀ B')
    (hE : Pure E) (hE' : Pure E')
    (hdiag : ∀ C : ℝ, 0 ≤ C → DiagonalEstimate m n B B' χ «ω» a b C)
    (loc : LocalShort m n χ B B' t₀) (hl : plateau l (7/4) 2)
    (hz : shortWeight «ω» α 0 = 1) (ht : ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*π*t₀)
    (hP : Pad P₀ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ K,
      let L := lateOp m n B B' E E' χ «ω» α l h
      ‖L‖ ≤ C ∧ ‖L - L.comp (P₀ h)‖ ≤ C*h ∧ RapidAt f 2 γ (k:ℝ) h L := by
  obtain ⟨K,hK,hb⟩ := S.bounded pair P H M O X Y hr hReady hclose hm hn hB hB' hE hE'
    hdiag loc hl hz ht
  obtain ⟨R,hR,hr'⟩ := S.localize hE hE' hl.1 hl.2.2.2.2 hP
  refine ⟨max K R,hK.trans_le (le_max_left _ _),?_⟩
  intro k
  filter_upwards [hb,hr',S.rapid hE hE' hl.1 hl.2.2.2.2 (k:ℝ),self_mem_nhdsWithin]
    with h hb' hr'' ht' hh C hC
  exact ⟨hb'.trans ((le_max_left _ _).trans hC),
    hr''.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC)
      (show 0 < h from hh).le),ht'⟩

#print axioms Stage.long_all
end Helmholtz.Nontrapping.ShellGain.Late
end
