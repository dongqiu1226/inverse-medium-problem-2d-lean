import Helmholtz.P1S6WeightedOps
import Helmholtz.P1S6WordCalculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Helmholtz.P1S6Pin

/-! Lemma 6.3, lines 2513–2555. Class C. Actual b derivatives of each symbol and the frozen parameter pullback. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def unitB (E : Type) [NormedAddCommGroup E] : Phase E := ((0:E),(0:E),(1:ℝ))
def bJet (n : ℕ) (a : Phase E → ℝ) := word (List.replicate n (unitB E)) a

theorem jet_weight {w : Phase E → ℝ} {a : ℝ → Phase E → ℝ} (h : Weighted w a) (n : ℕ) :
    Weighted w (fun N => bJet n (a N)) :=
  h.ordered _

theorem pin_deriv (x : E × E) (b : ℝ) : HasDerivAt (fun u => pin u x) (unitB E) b :=
  (hasDerivAt_const b x.1).prodMk ((hasDerivAt_const b x.2).prodMk (hasDerivAt_id' b))

theorem bJet_exact {a : Phase E → ℝ} (ha : ContDiff ℝ ∞ a) (n : ℕ) (x : E × E) :
    iteratedDeriv n (fun u => a (pin u x)) = fun b => bJet n a (pin b x) := by
  induction n with
  | zero => rw [iteratedDeriv_zero];rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext b
    have hh : ContDiff ℝ ∞ (bJet n a) := word_smooth ha _
    have hd := ((contDiff_infty_iff_fderiv.mp hh).1 (pin b x)).hasFDerivAt.comp_hasDerivAt
      b (pin_deriv x b)
    unfold bJet
    rw [List.replicate_succ]
    exact hd.deriv

theorem embed_le : ‖embed (E:=E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x.1,x.2,(0:ℝ))‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def,norm_zero,one_mul]
  exact max_le (norm_fst_le x) (max_le (norm_snd_le x) (norm_nonneg x))

theorem pin_smooth (b : ℝ) : ContDiff ℝ ∞ (pin (E:=E) b) :=
  contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)

theorem pin_bound {a : Phase E → ℝ} (ha : ContDiff ℝ ∞ a) (b : ℝ) (n : ℕ) (x : E × E) :
    ‖iteratedFDeriv ℝ n (a ∘ pin b) x‖ ≤ ‖iteratedFDeriv ℝ n a (pin b x)‖ := by
  let v : Phase E := ((0:E),(0:E),b)
  let g := fun y => a (y + v)
  have hg : ContDiff ℝ ∞ g := ha.comp (contDiff_id.add contDiff_const)
  have he (x : E × E) : embed x + v = pin b x := by
    change (x.1,x.2,(0:ℝ)) + ((0:E),(0:E),b) = (x.1,x.2,b)
    ext <;> simp
  have hh : a ∘ pin b = g ∘ embed := funext fun y => congrArg a (he y).symm
  rw [hh]
  refine (contract hg embed embed_le n x).trans_eq ?_
  unfold g
  rw [iteratedFDeriv_comp_add_right,he]

#print axioms unitB
#print axioms bJet
#print axioms jet_weight
#print axioms pin_deriv
#print axioms bJet_exact
#print axioms embed_le
#print axioms pin_smooth
#print axioms pin_bound
end Helmholtz.Instability.P1Flow

