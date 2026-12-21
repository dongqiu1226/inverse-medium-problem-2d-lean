import NextA1Duration
import NextA1Bridge
import NextA3Tail

/-!
The output diagonal cannot be active. Any witness would put the same
point of the footprint on both sides of a strict rise of the escape
function. This argument takes place in the chosen fixed C¹-neighborhood
and does not require the whole trajectory to approach the reference.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter
open scoped Topology Real ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.WFA3 (LocalShort)

variable {w f : Plane → ℝ} {Z : Set Phase} {ρ τ T d γ s t₀ : ℝ}
    {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {B : Symbol} {z : Phase}

theorem inactive (hg : 0 < γ) (f : Plane → ℝ) (d : ℝ) (B : Symbol) :
    ¬ Late.Active f d γ B B B := by
  intro h
  obtain ⟨q,hq,_⟩ := h.witnesses
  have hy : q.1 ∈ footprint B := ⟨q,hq,rfl⟩
  linarith [h.rises q.1 hy q.1 hy]

theorem diagonal_at_stage (pair : BilinearPlancherel)
    (S : Late.Stage w f Z ρ τ T d γ s m n χ «ω» α B B z)
    (loc : LocalShort m n χ B B t₀) (hz : shortWeight «ω» α 0 = 1)
    (ht : ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*π*t₀)
    {a b : ℝ} (H : TimeGap.Band χ «ω» a b T) :
    ∀ A : ℝ, 0 ≤ A → DiagonalEstimate m n B B χ «ω» a b A := by
  intro A hA
  obtain ⟨M⟩ := S.first
  obtain ⟨N⟩ := S.second
  have hb := S.left
  have ha := S.time.smooth
  obtain ⟨J,hJ,hj⟩ := S.dropped hb hb S.inside S.inside S.start S.start 0
  obtain ⟨K,hK,hk⟩ := local_short_operator M.smooth N.smooth S.profile hb hb hb hb
    loc (weights_short H ha) hz (short_support H α) ht
  obtain ⟨C,hC,hc⟩ := field_cap m H hb hb
  obtain ⟨C',hC',hc'⟩ := field_cap n H hb hb
  obtain ⟨q,hq⟩ := H.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport H.compact.norm
  have hd (t : ℝ) (_ : t ∈ Icc (-T) T) : |«ω» t| ≤ ‖«ω» q‖ := hq t
  let X := twoLoss a b A (timeCap T ‖«ω» q‖ (C+C'))
  let L := K+(X+J)*(area (footprint B)+1)
  have hX : 0 ≤ X := two_loss_nn a b hA (time_cap_nn T (norm_nonneg _) (by positivity))
  have hvol : 0 ≤ area (footprint B) := ENNReal.toReal_nonneg
  have hL : 0 < L := by unfold L;positivity
  refine ⟨Real.sqrt L,by positivity,?_⟩
  filter_upwards [hj,hk,field_joint M hb S.profile,field_joint N hb S.profile,
    self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with h hj hk hw hv h₀ h₁ R hR hS hW hV
  have hh : 0 < h := h₀
  have hu : h ≤ 1 := le_of_lt h₁
  obtain ⟨Q,hQ,hk'⟩ := hk
  obtain ⟨P,hP⟩ := create_measurement a b hR (footprint_compact hb)
    (fun x hx E => Or.inl (hS x hx E))
  have hp := gram_acts hh hP hP
  refine ⟨P,hP,hp,norm_factor hh hL.le hP hp ?_⟩
  let W := fieldKernel m B B χ h
  let V := fieldKernel n B B χ h
  have htime (x y : Plane) : ‖productKernel a b h χ R R x y -
        piece h T (wholeWeight «ω») W V x y‖ ≤ X := by
    have he := two_times pair hh hu le_rfl hA (add_nonneg hC.le hC'.le) (norm_nonneg _)
      hR hR hw hv H.smooth.continuous (stopped H) H.even hd
      (fun t _ x y => (hc h hh t x y).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC'.le) (sq_nonneg _)))
      (fun t _ x y => (hc' h hh t x y).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) (sq_nonneg _))) hW hV x y
    rwa [Real.rpow_zero,mul_one] at he
  have hbound (x y : Plane) : ‖productKernel a b h χ R R x y -
        piece h T (shortWeight «ω» α) W V x y‖ ≤ X+J := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (piece h T (wholeWeight «ω») W V x y) _).trans
      (add_le_add (htime x y) ?_)
    rw [split_piece h T H.smooth.continuous ha.continuous hw hv]
    exact (hj (inactive S.win.gap f d B) x y).trans
      (mul_le_of_le_one_right hJ.le (by simpa using hu))
  have hm := (product_continuous hh hR hR a b).measurable.sub
    (piece_measurable h T (weights_short H ha).continuous hw hv)
  have hpair : supportedPair (footprint B)
      (fun x y => productKernel a b h χ R R x y - piece h T (shortWeight «ω» α) W V x y) := by
    intro x y hxy
    dsimp only
    rw [diagonal_support a b h χ hS x y hxy,
      piece_support h T _ V (field_support hb hh m χ) x y hxy,sub_self]
  have hsub := compact_schur (footprint_compact hb) (subtract_kernel hp hQ)
    hm hpair (by positivity : 0 < X+J) hbound
  calc
    ‖gramOperator h P P‖ = ‖Q+(gramOperator h P P-Q)‖ := by congr 1;abel
    _ ≤ L := (norm_add_le _ _).trans (add_le_add hk' hsub)

end Helmholtz.Nontrapping.ShellGain.Early
end
