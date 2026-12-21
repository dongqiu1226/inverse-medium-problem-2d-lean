import WFC3BandCut
import WFC3BandRate
import WFC3Detection
import Helmholtz.Block
import Helmholtz.MainCritical

/-! TeX 2616–2634. Pass from the two upstream alternatives in the proof
of Proposition 4.1 to the low-window estimate for the same twins.
The upstream BlockInput remains a project obligation. -/
noncomputable section
open Set Filter MeasureTheory Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Critical
open scoped Real ContDiff Topology
namespace Helmholtz.Instability.Strip.Band

def input (S : Set Medium) (F : Forward) : Prop :=
  ∃ a b d C A δ : ℝ, 0 < a ∧ a < b ∧ 0 < d ∧ 0 < C ∧ 0 < A ∧ 0 < δ ∧
    ∀ p ∈ S, ∀ m ∈ S, ∀ h : ℝ, 0 < h → h < d →
      BlockInput (mismatch F p m) a b h C δ
        (normAt p m (trunc (A/h))) (normAt p m negative) (normAt p m (cutoff h))

def cost (a b C δ A : ℝ) :=
  blockCost C δ a b * (Real.sqrt (b-a) + ((1+A^2)^(1/8:ℝ)+1))

theorem estimate {p m : Medium} (hp : ContDiff ℝ ∞ p.n) (hm : ContDiff ℝ ∞ m.n)
    {a b C δ A h : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < C) (hd : 0 < δ)
    (hh : 0 < h) (hu : h ≤ 1) {F : Forward}
    (he : ContinuousOn (mismatch F p m) (Ioi 0))
    (hi : BlockInput (mismatch F p m) a b h C δ
      (normAt p m (trunc (A/h))) (normAt p m negative) (normAt p m (cutoff h))) :
    BddAbove (mismatch F p m '' Icc (a/h) (b/h)) ∧
    normAt p m (cutoff h) ≤
      cost a b C δ A * Real.sqrt h * maximum (mismatch F p m) (Icc (a/h) (b/h)) +
      cost a b C δ A * h^(1/4:ℝ) * energyError p m := by
  let e := mismatch F p m
  let I := Icc (a/h) (b/h)
  let M := maximum e I
  have hc' : ContinuousOn e I :=
    he.mono fun k hk => (div_pos ha hh).trans_le hk.1
  have hb := (isCompact_Icc.image_of_continuousOn hc').bddAbove
  have hmax (k : ℝ) (hk : k ∈ I) : 0 ≤ e k ∧ e k ≤ M :=
    ⟨mismatch_nonneg _ _ _ _, le_csSup hb (mem_image_of_mem e hk)⟩
  have hM : 0 ≤ M := by
    have hy := hmax (a/h) (left_mem_Icc.mpr (div_le_div_of_nonneg_right hab.le hh.le))
    exact hy.1.trans hy.2
  have hI : IntegrableOn (fun k => e k ^ 2) I :=
    (hc'.pow 2).integrableOn_compact isCompact_Icc
  have hw := window_sup hh hab.le hM hI hmax
  have hf := frequency_block hh hu hab.le hc.le hd (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hI hi
  have hq := quarter_error hp hm hh hu A
  have he' : 0 ≤ energyError p m := norm_nonneg _
  have hk : 0 < blockCost C δ a b := by unfold blockCost; positivity
  refine ⟨hb,hf.trans ?_⟩
  rw [mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
    rw [show blockCost C δ a b * Real.sqrt h * (Real.sqrt (b-a) * M) =
      (blockCost C δ a b * Real.sqrt (b-a)) * Real.sqrt h * M by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hk.le)
      (Real.sqrt_nonneg _)) hM
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hq hk.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hk.le)
      (by positivity)) he'

variable {Y : Type*} [NormedAddCommGroup Y] {M : Model Y} {ε T : ℝ}

theorem block_on_family {S : Set Medium} {F : Forward}
    (he : ∀ p ∈ S, ∀ m ∈ S, ContinuousOn (mismatch F p m) (Ioi 0))
    (hi : input S F) :
    ∃ a b C N₀ : ℝ, 0 < a ∧ a < b ∧ 0 < C ∧
      ∀ x : Twins M ε T, x.val.1 ∈ S → x.val.2 ∈ S →
        ∀ N ≥ N₀, HalfBand x.val.1 x.val.2 N → blockAt F a b C x N := by
  obtain ⟨a,b,d,C,A,δ,ha,hab,hd,hc,_,hδ,ht⟩ := hi
  have hlim : Tendsto (fun N : ℝ => (3:ℝ)/(2*N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually (gt_mem_nhds (lt_min hd zero_lt_one))))
  refine ⟨2*a/3,2*b/3,cost a b C δ A,N₀,by positivity,by linarith,?_,?_⟩
  · unfold cost blockCost; positivity
  intro x hp hm N hN h
  obtain ⟨hn,h'⟩ := h₀ N hN
  obtain ⟨hd',hu⟩ := lt_min_iff.mp h'
  have hh : 0 < 3/(2*N) := by positivity
  have hs := x.property.1.1.1
  have hs' := x.property.2.1.1
  have hcut := lower hs hs' hn h
  have hb := estimate hs hs' ha hab hc hδ hh hu.le (he _ hp _ hm) (ht _ hp _ hm _ hh hd')
  rw [show a / (3/(2*N)) = 2*a/3*N by field_simp <;> ring,
      show b / (3/(2*N)) = 2*b/3*N by field_simp <;> ring] at hb
  exact ⟨hb.1,hcut.trans hb.2⟩

#print axioms estimate
#print axioms block_on_family
end Helmholtz.Instability.Strip.Band
end
