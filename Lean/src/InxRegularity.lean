import InxHolder

/-!
Paper 2035–2049 and 241–246. Fix the regularity and the target
Hölder radius first. The same amplitude upper bound works for all
positive angular orders and for both media. The Sε conclusion is
requested only when the Sobolev exponent equals the Hölder order.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ContDiff

namespace Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Concentration Helmholtz.Concentration.Virial

def differenceFromOne (n : Plane → ℝ) (z : Plane) := n z - 1

def SmallClass (l : ℕ) (β ε : ℝ) (n : Plane → ℝ) : Prop :=
  tsupport (differenceFromOne n) ⊆ Metric.closedBall 0 (1/2) ∧
  HolderBudget l β ε (differenceFromOne n)

def Regular (l : ℕ) (β ε s : ℝ) (n : Plane → ℝ) : Prop :=
  let f := differenceFromOne n
  Integrable (sobolevDensity s f) ∧ sobolevNorm s f ≤ 1 ∧
  HolderBudget 1 1 1 f ∧
  (s = (l:ℝ)+β → SmallClass l β ε n) ∧ allLaunches n ∧ escapes n

theorem small_support {f : Plane → ℝ} (h : ∀ z, 1/4 ≤ ‖z‖ → f z = 0) :
    tsupport f ⊆ Metric.closedBall 0 (1/2) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h₀
  exact hz (h z (by linarith))

theorem wave_zero (N : ℕ) (a : ℝ) (z : Plane) (hz : 1/4 ≤ ‖z‖) :
    Angular.wave N a z = 0 := by
  rw [Angular.wave,Angular.mode_zero N (Or.inr hz),mul_zero]

theorem contrast_eq (N : ℕ) (a : ℝ) :
    differenceFromOne (Angular.medium N a) = Angular.wave N a := by
  ext z
  unfold differenceFromOne Angular.medium Angular.wave
  ring

def requiredOrder (s : ℝ) (l : ℕ) := max 2 (max (l+1) ⌈s⌉₊)
def regularCost (s : ℝ) (l : ℕ) := sobolevCost (requiredOrder s l) + l + 4

theorem amplitude_priors (hp : AxisPlancherel) {s β ε A N : ℝ} {l : ℕ}
    (hs : 2 ≤ s) (hβ : 0 < β) (hu : β ≤ 1) (hA : 0 ≤ A) (hN : 1 ≤ N)
    (hsmall : regularCost s l * A ≤ min 1 ε) {n : Plane → ℝ}
    (hf : ContDiff ℝ ∞ (differenceFromOne n))
    (hz : ∀ z, 1/4 ≤ ‖z‖ → differenceFromOne n z = 0)
    (hb : ∀ j : ℕ, j ≤ requiredOrder s l → ∀ z,
      ‖iteratedFDeriv ℝ j (differenceFromOne n) z‖ ≤ A*N^((j:ℝ)-s))
    (h₁ : allLaunches n) (h₂ : escapes n) : Regular l β ε s n := by
  let r := requiredOrder s l
  have hr : s ≤ (r:ℝ) := by
    have h : ⌈s⌉₊ ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    exact (Nat.le_ceil s).trans (by exact_mod_cast h)
  have hc : 0 ≤ sobolevCost r := Real.sqrt_nonneg _
  have hw : sobolevCost r ≤ regularCost s l := by
    change sobolevCost r ≤ sobolevCost r + l + 4
    linarith [Nat.cast_nonneg (α := ℝ) l]
  have hl : (l:ℝ)+3 ≤ regularCost s l := by
    change (l:ℝ)+3 ≤ sobolevCost r + l + 4
    linarith
  have h4 : (1:ℝ)+3 ≤ regularCost s l := by
    change (1:ℝ)+3 ≤ sobolevCost r + l + 4
    linarith [Nat.cast_nonneg (α := ℝ) l]
  have h₀ := hsmall.trans (min_le_left _ _)
  obtain ⟨hi,hn⟩ := weighted_prior hp hf (fun z h ↦ hz z (by linarith))
    hN (by linarith : 0 ≤ s) hr hA hb
  refine ⟨hi,hn.trans ((mul_le_mul_of_nonneg_right hw hA).trans h₀),?_,?_,h₁,h₂⟩
  · refine holder_mono (holder_prior (s := s) hf hA hN zero_le_one le_rfl ?_ ?_) ?_
    · norm_num; linarith
    · intro j hj
      exact hb j (hj.trans (le_max_left _ _))
    · simpa only [Nat.cast_one] using (mul_le_mul_of_nonneg_right h4 hA).trans h₀
  · intro he
    refine ⟨small_support hz,holder_mono (holder_prior hf hA hN hβ.le hu he.ge ?_) ?_⟩
    · intro j hj
      exact hb j (hj.trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (mul_le_mul_of_nonneg_right hl hA).trans
        (hsmall.trans (min_le_right _ _))

theorem bounded_amplitudes (hp : AxisPlancherel) {s β ε : ℝ} (l : ℕ)
    (hs : 2 ≤ s) (hβ : 0 < β) (hu : β ≤ 1) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ b : ℝ, |b| ≤ B → ∀ N : ℕ, 1 ≤ N →
      ∀ i, Regular l β ε s (signedMedium N (b/(N:ℝ)^s) i) := by
  let r := requiredOrder s l
  obtain ⟨A,B,E,hA,hB,_,hpairs⟩ := Angular.paired_modes r
  have hc : 0 < regularCost s l := by
    unfold regularCost sobolevCost
    positivity
  let b₀ := min B (min 1 ε / (regularCost s l * A))
  refine ⟨b₀,by unfold b₀; positivity,?_⟩
  intro b hb N hN i
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have heach (v : ℝ) (hv : |v| ≤ b₀) :
      Regular l β ε s (Angular.medium N (v/(N:ℝ)^s)) := by
    have hv' := hv.trans (min_le_left _ _)
    have hj := (le_div_iff₀ (mul_pos hc hA)).mp (hv.trans (min_le_right _ _))
    have hsmall : regularCost s l * (|v| * A) ≤ min 1 ε := by
      rw [mul_left_comm]
      exact hj
    obtain ⟨_,_,h₁,_,h₂,_,_,_,_,_,_,_,hd,_⟩ := hpairs N hN s hs v hv'
    refine amplitude_priors hp hs hβ hu (by positivity : 0 ≤ |v| * A) hN' hsmall
      ?_ ?_ ?_ h₁ h₂
    · rw [contrast_eq]
      exact Angular.wave_smooth _ _
    · rw [contrast_eq]
      exact wave_zero _ _
    · rw [contrast_eq]
      exact hd
  cases i with
  | false => exact heach b hb
  | true =>
    have hh := heach (-b) (by rwa [abs_neg])
    rw [neg_div] at hh
    exact hh

#print axioms small_support
#print axioms wave_zero
#print axioms contrast_eq
#print axioms amplitude_priors
#print axioms bounded_amplitudes

end Helmholtz.Optimality.AngularParity.Disk.LogTail
end
