import Helmholtz.P1S6AvgNested
import Helmholtz.P1S6MomentumMask

/-! Lemma 6.3, lines 2513–2555. Class C. Rapid cutoff error without Taylor moments. If K fixes the smaller mask L, then (1−K)(1−L)^r = 1−K. Each factor 1−L gains one power of h. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Cutoff
open MeasureTheory Filter
open scoped Topology

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}

variable [SFinite μ] [Measure.IsAddRightInvariant μ]
  {φ ψ : E → ℝ} {K L : Mask E} {w : E × E → ℝ} {a : ℕ → Slice E}
  {t : ℕ → ℝ} {T : ℝ}

theorem mask_absorb (hφ : Density μ φ) (hψ : Density μ ψ) (hs : Nested μ φ ψ)
    (hk : Realizes μ φ K) (hl : Realizes μ ψ L)
    (ha : SymbolSequence w a) (hw : Good w)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ T) (i : ℕ) :
    K (t i) (L (t i) (a i)) = L (t i) (a i) := by
  have hf := avg_bounded (f:=a) ha hw hψ ht ht'
  obtain ⟨C,h⟩ := global_bound (f:=a) ha hw.range
  rw [mask_apply hl ha hw,mask_apply hk (a:=fun j => avg μ ψ (t j) (a j)) hf hw _ i]
  exact absorb_avg hφ hψ hs (ha.1 i).continuous (h i) (t i)

theorem mask_rapid (hφ : Density μ φ) (hψ : Density μ ψ) (hs : Nested μ φ ψ)
    (hk : Realizes μ φ K) (ha : SymbolSequence w a) (hw : Good w)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ T) (r : ℕ) :
    SymbolSequence w (fun i => (t i^r)⁻¹ • (a i - K (t i) (a i))) := by
  obtain ⟨L,hl⟩ := exists_mask hψ
  induction r generalizing a with
  | zero =>
    simp only [pow_zero,inv_one,one_smul,mask_apply hk ha hw]
    exact delta_bounded (f:=a) ha hw hφ ht ht'
  | succ r ih =>
    let d (i) := (t i)⁻¹ • (a i - L (t i) (a i))
    have hd : SymbolSequence w d := by
      simp only [d,mask_apply hl ha hw]
      exact delta_normalized (f:=a) ha hw hψ ht ht'
    have he (i) : (t i^(r+1))⁻¹ • (a i - K (t i) (a i)) =
        (t i^r)⁻¹ • (d i - K (t i) (d i)) := by
      rw [pow_succ,mul_inv,mul_smul]
      unfold d
      rw [map_smul,map_sub,mask_absorb hφ hψ hs hk hl ha hw ht ht' i,
        ← smul_sub,sub_sub_sub_cancel_right]
    simp_rw [he]
    exact ih hd


#print axioms mask_absorb
#print axioms mask_rapid
end Cutoff
end Helmholtz.Instability.P1Flow

