import Helmholtz.P1S6StripEnergy

/-! Section 6. Uniform polynomial and rapid bounds. The index type can include the
frequency, the patch, the incident direction and all auxiliary parameters. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

structure Growth {ι : Type*} (k : ι → ℝ) (d : ℕ) (u : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ u i
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, u i ≤ C * k i^d

def Rapid {ι : Type*} (k u : ι → ℝ) :=
  ∀ n : ℕ, Growth k 0 (fun i => k i^n * u i)

variable {ι : Type*} {k u v : ι → ℝ} {d e : ℕ} {c : ℝ}

theorem Growth.constant (k : ι → ℝ) (hc : 0 ≤ c) : Growth k 0 (fun _ => c) :=
  ⟨fun _ => hc,c,hc,fun _ => by simp⟩

theorem Growth.self (hk : ∀ i, 1 ≤ k i) : Growth k 1 k :=
  ⟨fun i => by linarith [hk i],1,zero_le_one,fun _ => by simp⟩

theorem Growth.mono (hu : Growth k d u) (hv : ∀ i, 0 ≤ v i) (h : ∀ i, v i ≤ u i) :
    Growth k d v := by
  obtain ⟨C,hC,hb⟩ := hu.bound
  exact ⟨hv,C,hC,fun i => (h i).trans (hb i)⟩

theorem Growth.raise (hu : Growth k d u) (hk : ∀ i, 1 ≤ k i) (h : d ≤ e) : Growth k e u := by
  obtain ⟨C,hC,hb⟩ := hu.bound
  exact ⟨hu.nonneg,C,hC,fun i => (hb i).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hk i) h) hC)⟩

theorem Growth.add (hu : Growth k d u) (hv : Growth k d v) :
    Growth k d (fun i => u i + v i) := by
  obtain ⟨C,hC,hb⟩ := hu.bound
  obtain ⟨D,hD,ha⟩ := hv.bound
  refine ⟨fun i => add_nonneg (hu.nonneg i) (hv.nonneg i),C+D,add_nonneg hC hD,fun i => ?_⟩
  rw [add_mul]
  exact add_le_add (hb i) (ha i)

theorem Growth.mul (hu : Growth k d u) (hv : Growth k e v) :
    Growth k (d+e) (fun i => u i * v i) := by
  obtain ⟨C,hC,hb⟩ := hu.bound
  obtain ⟨D,hD,ha⟩ := hv.bound
  refine ⟨fun i => mul_nonneg (hu.nonneg i) (hv.nonneg i),C*D,mul_nonneg hC hD,fun i => ?_⟩
  have h := mul_le_mul (hb i) (ha i) (hv.nonneg i) ((hu.nonneg i).trans (hb i))
  rw [pow_add]
  exact h.trans_eq (by ring)

theorem Growth.scale (hu : Growth k d u) (hc : 0 ≤ c) :
    Growth k d (fun i => c * u i) := by
  simpa only [Nat.zero_add] using (Growth.constant k hc).mul hu

theorem Growth.pow (hu : Growth k d u) (n : ℕ) : Growth k (d*n) (fun i => u i^n) := by
  obtain ⟨C,hC,hb⟩ := hu.bound
  refine ⟨fun i => pow_nonneg (hu.nonneg i) _,C^n,pow_nonneg hC _,fun i => ?_⟩
  simpa only [mul_pow,pow_mul] using pow_le_pow_left₀ (hu.nonneg i) (hb i) n

theorem Rapid.bounded (hu : Rapid k u) : Growth k 0 u := by simpa using hu 0

theorem Rapid.mul (hu : Rapid k u) (hv : Growth k d v) :
    Rapid k (fun i => u i * v i) := by
  intro n
  obtain ⟨D,hD,hb⟩ := hv.bound
  refine ((hu (n+d)).scale hD).mono (fun i => ?_) (fun i => ?_)
  · rw [← mul_assoc]
    exact mul_nonneg ((hu n).nonneg i) (hv.nonneg i)
  · rw [← mul_assoc,pow_add]
    exact (mul_le_mul_of_nonneg_left (hb i) ((hu n).nonneg i)).trans_eq (by ring)

theorem Rapid.pow_two (hu : Rapid k u) : Rapid k (fun i => u i^2) := by
  simpa only [sq] using hu.mul hu.bounded

theorem Rapid.of_square (hu : ∀ i, 0 ≤ u i) (hk : ∀ i, 1 ≤ k i)
    (hs : Rapid k (fun i => u i^2)) : Rapid k u := by
  intro n
  obtain ⟨C,hC,hb⟩ := (hs (n*2)).bound
  refine ⟨fun i => mul_nonneg (pow_nonneg (by linarith [hk i]) _) (hu i),
    Real.sqrt C,Real.sqrt_nonneg _,fun i => ?_⟩
  rw [pow_zero,mul_one]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,← pow_mul]
  simpa using hb i

#print axioms Growth.constant
#print axioms Growth.self
#print axioms Growth.mono
#print axioms Growth.raise
#print axioms Growth.add
#print axioms Growth.mul
#print axioms Growth.scale
#print axioms Growth.pow
#print axioms Rapid.bounded
#print axioms Rapid.mul
#print axioms Rapid.pow_two
#print axioms Rapid.of_square
end Helmholtz.Instability.P1Strip
