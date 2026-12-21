import Helmholtz.P1S6Direct
import Helmholtz.P1S6HighTransfer

/-! Lemma 6.3, lines 2513–2555. Class C. Recover the scattered field and source estimates and crude derivatives from the resolvent equation. These identities use the same Q as the measured generator. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
open Complex Difference

open GeneratorScales Original

variable (G : ℝ → Action V) (Q L : Action V) (U : V)
  (pair : V →L[ℝ] V →L[ℝ] H)

def sourceAt (b : ℝ) := (L + b • Q) (total G Q L U b)

def width (C : ℝ) := C + fieldCost 0 C + C*fieldCost 0 C

theorem width_le {C : ℝ} (hc : 1 ≤ C) :
    C ≤ width C ∧ fieldCost 0 C ≤ width C ∧ C*fieldCost 0 C ≤ width C := by
  have hh := zero_lt_one.trans_le hc
  have hf : 0 ≤ fieldCost 0 C := by unfold fieldCost;positivity
  unfold width
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem crude_pos (m : ℕ) {C : ℝ} (hc : 1 ≤ C) : 0 < directCost m C := by
  have hh := zero_lt_one.trans_le hc
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  unfold directCost fieldCost
  positivity

omit [IsScalarTower ℝ ℂ V] in
theorem free_identity (free cut : Act V) (b : ℝ)
    (hf : ∀ v, G b v = free (v + (L + b • Q) (G b v)))
    (hs : ∀ v, cut ((L + b • Q) v) = (L + b • Q) v) :
    total G Q L U b = U + (free.comp cut) (sourceAt G Q L U b) := by
  let y := L U + b • Q U
  have he : sourceAt G Q L U b = y + (L + b • Q) (G b y) := by
    unfold sourceAt total
    rw [map_add];rfl
  have hu : cut (sourceAt G Q L U b) = sourceAt G Q L U b := hs _
  change U + G b y = U + free (cut _)
  rw [hu,he]
  exact congrArg (fun w => U+w) (hf y)

omit [IsScalarTower ℝ ℂ V] [NormedSpace ℂ V] in
theorem field_width {O : Set ℝ} {b k C : ℝ}
    (hc : 1 ≤ C) (hk : 1 ≤ k) (ho : IsOpen O) (hb : b ∈ O)
    (hg : ∀ t ∈ O, ∀ s ∈ O, ∀ v, G s v - G t v = (s-t) • G t (Q (G s v)))
    (hr : ‖G b‖ ≤ C*k) (hq : ‖Q‖ ≤ C) (hl : ‖L + b • Q‖ ≤ C) (hu : ‖U‖ ≤ C) :
    ‖total G Q L U b‖ ≤ width C*k ∧ ‖sourceAt G Q L U b‖ ≤ width C*k := by
  have h := (total_jet (m:=0) G Q L U hc hk ho hb hg hr hq hl hu).base
  have rwid := width_le hc
  have hh := ((L + b • Q).le_opNorm (total G Q L U b)).trans
    (mul_le_mul hl h (norm_nonneg _) (zero_le_one.trans hc))
  rw [← mul_assoc] at hh
  exact ⟨h.trans (mul_le_mul_of_nonneg_right rwid.2.1 (zero_le_one.trans hk)),
    hh.trans (mul_le_mul_of_nonneg_right rwid.2.2 (zero_le_one.trans hk))⟩


#print axioms sourceAt
#print axioms width
#print axioms width_le
#print axioms crude_pos
#print axioms free_identity
#print axioms field_width
end Model
end Helmholtz.Instability.P1Flow

