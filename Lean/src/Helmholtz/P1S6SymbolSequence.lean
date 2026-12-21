import Helmholtz.P1S6Threshold
import Helmholtz.P1S6ParameterJet

/-! Lemma 6.3, lines 2513–2555. Class C. Pointwise seminorm conditions for a bounded sequence in S(w). The diagonal normalization is identical at every derivative order. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open P1Uniform

def SymbolSequence (w : E × E → ℝ) (u : ℕ → E × E → ℝ) :=
  (∀ i, ContDiff ℝ ∞ (u i)) ∧ ∀ j : ℕ, ∃ C : ℝ, ∀ (i : ℕ) (x : E × E),
    ‖iteratedFDeriv ℝ j (u i) x‖ ≤ C * w x

def frozenJet (a : ℝ → Phase E → ℝ) (j : ℕ) (N b : ℝ) := bJet j (a N) ∘ pin b

theorem frozenJet_exact {a : ℝ → Phase E → ℝ} {N : ℝ}
    (hs : ContDiff ℝ ∞ (a N)) (j : ℕ) (b : ℝ) (x : E × E) :
    frozenJet a j N b x = iteratedDeriv j (fun u => a N (pin u x)) b :=
  (congrFun (bJet_exact hs j x) b).symm

theorem normalize_symbol {a : ℝ → Phase E → ℝ} {w : E × E → ℝ}
    (ha : Weighted (fun y => w (project y)) a) (j : ℕ)
    {N b : ℕ → ℝ} (hn : ∀ i, 1 ≤ N i) (hb : ∀ i, |b i| ≤ ((N i)^3)⁻¹) :
    SymbolSequence w (fun i => ((N i)^i)⁻¹ • frozenJet a j (N i) (b i)) := by
  have hs := jet_weight ha j
  have hh (i : ℕ) : ContDiff ℝ ∞ (frozenJet a j (N i) (b i)) :=
    (hs.smooth _ (hn i)).comp (pin_smooth _)
  refine ⟨fun i => (hh i).const_smul ((N i)^i)⁻¹,fun n => ?_⟩
  obtain ⟨C,L,hC,h⟩ := hs.bound n
  have hp : PowerBound N (fun i => C*(N i)^L) :=
    ⟨C,zero_lt_one.trans_le hC,L,fun _ => le_rfl⟩
  obtain ⟨A,hA⟩ := hp.normalize hn id
  refine ⟨A,fun i x => ?_⟩
  have hk := inv_pos.mpr (pow_pos (zero_lt_one.trans_le (hn i)) i)
  have hq := (pin_bound (hs.smooth (N i) (hn i)) (b i) n x).trans (h _ (hn i) _ (hb i))
  rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp (hh i) n).contDiffAt,
    norm_smul,Real.norm_of_nonneg hk.le]
  refine (mul_le_mul_of_nonneg_left hq hk.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hA i) (ha.nonneg (pin (b i) x))

#print axioms SymbolSequence
#print axioms frozenJet
#print axioms frozenJet_exact
#print axioms normalize_symbol
end Helmholtz.Instability.P1Flow

