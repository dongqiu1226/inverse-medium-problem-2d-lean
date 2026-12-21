import Helmholtz.Concentration

/- Lemma 5.9, construction at lines 3006–3010 and 3096–3099.
Select every regularity order before choosing h. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair

def jetOrder (J : ℕ) (m : ℝ) (j : ℕ) : ℕ := J + ⌈m⌉₊ + 6 + 2*(J-j)
def decayOrder (J : ℕ) (m : ℝ) : ℕ := 2*jetOrder J m 0 + J + 4

theorem choose_order {M : ℝ} (hM : 0 < M) :
    ∃ J : ℕ, 1 ≤ J ∧ M+2 < (J:ℝ) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (M+2)
  exact ⟨J,by exact_mod_cast (show (1:ℝ) ≤ J by linarith),hJ⟩

theorem decay_admissible (J : ℕ) (m : ℝ) :
    6 ≤ jetOrder J m 0 ∧ max 20 (jetOrder J m 0+8) ≤ max 20 (decayOrder J m) ∧
    2*jetOrder J m 0+J+4 ≤ max 20 (decayOrder J m) := by
  unfold decayOrder jetOrder
  omega

theorem coefficient_room {J j l k : ℕ} (m : ℝ) (hj : j ≤ J) (hl : l < j)
    (hk : k < j) :
    jetOrder J m j+2 ≤ jetOrder J m l ∧
    jetOrder J m j+1+k ≤ jetOrder J m 0 := by
  unfold jetOrder
  omega

theorem terminal_room {J j ℓ : ℕ} {m β : ℝ} (hj : j ≤ J) (he : m = (ℓ:ℝ)+β)
    (hβ : 0 ≤ β) :
    max (ℓ+1) (J+3) ≤ jetOrder J m j - 1 := by
  have hb : (ℓ:ℝ) ≤ ⌈m⌉₊ := (show (ℓ:ℝ) ≤ m by linarith).trans (Nat.le_ceil _)
  have hl : ℓ ≤ ⌈m⌉₊ := by exact_mod_cast hb
  unfold jetOrder
  omega

theorem prepare_profile (b1 : FiniteAreaGoal) {c M : ℝ} (m : ℝ)
    (hc : 0 < c) (hc' : c < 1/32) (hM : 0 < M) :
    ∃ (J D : ℕ) (q : Plane → ℝ) (G : Plane → ℂ),
      1 ≤ J ∧ M+2 < (J:ℝ) ∧ 2*jetOrder J m 0+J+4 ≤ D ∧
      AreaWitness c (jetOrder J m 0) D q G := by
  obtain ⟨J,hj,hJ⟩ := choose_order hM
  obtain ⟨hr,hd,hd'⟩ := decay_admissible J m
  obtain ⟨q,G,h⟩ := b1 c hc hc' _ _ hr hd
  exact ⟨J,max 20 (decayOrder J m),q,G,hj,hJ,hd',h⟩

#print axioms choose_order
#print axioms decay_admissible
#print axioms coefficient_room
#print axioms terminal_room
#print axioms prepare_profile
end Helmholtz.Concentration.MetricPair
end
