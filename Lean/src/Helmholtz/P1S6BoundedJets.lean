import Helmholtz.P1S6SymbolSequence

/-! Lemma 6.3, lines 2513–2555. Class C. Elementary operations on bounded symbol sequences in arbitrary finite-dimensional coordinate spaces. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def BoundedJets (w : E → ℝ) (f : ℕ → E → F) :=
  (∀ i, ContDiff ℝ ∞ (f i)) ∧ ∀ j : ℕ, ∃ C : ℝ, ∀ (i : ℕ) (x : E),
    ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C*w x

namespace BoundedJets
variable {w v : E → ℝ} {a d : ℕ → E → F}

theorem upto (ha : BoundedJets w a) (hw : ∀ x, 0 ≤ w x) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (a i) x‖ ≤ C*w x := by
  induction n with
  | zero =>
    obtain ⟨C,h⟩ := ha.2 0
    refine ⟨max 0 C,le_max_left _ _,fun i x j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact (h i x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw x))
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,g⟩ := ha.2 (n+1)
    refine ⟨max C D,hC.trans (le_max_left _ _),fun i x j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hj'
    · exact (g i x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw x))
    exact (h i x j (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw x))

theorem add (ha : BoundedJets w a) (hd : BoundedJets w d) :
    BoundedJets w (fun i x => a i x + d i x) := by
  refine ⟨fun i => (ha.1 i).add (hd.1 i),fun n => ?_⟩
  obtain ⟨C,h⟩ := ha.2 n
  obtain ⟨D,g⟩ := hd.2 n
  refine ⟨C+D, fun i x => ?_⟩
  rw [add_mul]
  exact add_bound (ha.1 i) (hd.1 i) (h i x) (g i x)

theorem product {g : ℕ → E → ℝ} (hg : BoundedJets v g) (ha : BoundedJets w a)
    (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x) :
    BoundedJets (fun x => v x*w x) (fun i x => g i x • a i x) := by
  refine ⟨fun i => (hg.1 i).smul (ha.1 i),fun n => ?_⟩
  obtain ⟨C,_,h⟩ := hg.upto hv n
  obtain ⟨D,_,l⟩ := ha.upto hw n
  refine ⟨2^n*C*D,fun i x => ?_⟩
  exact (smul_bound (hg.1 i) (ha.1 i) (h i x) (l i x)).trans_eq (by ring)

theorem scale (ha : BoundedJets w a) {c : ℕ → ℝ} {D : ℝ} (h : ∀ i, ‖c i‖ ≤ D) :
    BoundedJets w (fun i => c i • a i) := by
  refine ⟨fun i => (ha.1 i).const_smul (c i),fun n => ?_⟩
  obtain ⟨C,hC⟩ := ha.2 n
  refine ⟨D*C,fun i x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp (ha.1 i) n).contDiffAt,
    norm_smul,mul_assoc]
  exact mul_le_mul (h i) (hC i x) (norm_nonneg _) ((norm_nonneg _).trans (h i))

theorem pullback (ha : BoundedJets w a)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : G →L[ℝ] E) (hl : ‖L‖ ≤ 1) :
    BoundedJets (fun x => w (L x)) (fun i => a i ∘ L) := by
  refine ⟨fun i => (ha.1 i).comp L.contDiff,fun n => ?_⟩
  obtain ⟨C,h⟩ := ha.2 n
  exact ⟨C,fun i x => (contract (ha.1 i) L hl n x).trans (h i _)⟩

theorem ordered {w : Phase E → ℝ} {a : ℕ → Phase E → F} (ha : BoundedJets w a)
    (l : List (Phase E)) : BoundedJets w (fun i => word l (a i)) := by
  induction l with
  | nil => exact ha
  | cons z l ih =>
    have hs (i) := (contDiff_infty_iff_fderiv.mp (ih.1 i)).2
    refine ⟨fun i => (hs i).clm_apply (contDiff_const (c:=z)),fun n => ?_⟩
    obtain ⟨C,h⟩ := ih.2 (n+1)
    refine ⟨‖z‖*C,fun i x => ?_⟩
    refine (norm_iteratedFDeriv_clm_apply_const (c:=z)
      (contDiff_infty.mp (hs i) n).contDiffAt (n:=n) le_rfl).trans ?_
    rw [norm_iteratedFDeriv_fderiv,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i x) (norm_nonneg _)


#print axioms upto
#print axioms add
#print axioms product
#print axioms scale
#print axioms pullback
#print axioms ordered
end BoundedJets
#print axioms BoundedJets
end Helmholtz.Instability.P1Flow

