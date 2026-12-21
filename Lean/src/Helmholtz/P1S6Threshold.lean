import Helmholtz.P1S6Uniform

/-! Lemma 6.3, lines 2533–2555. Class C. A uniform threshold for h.
All parameters N ≥ 1, including fixed N, are covered if the symbol bounds
at each order hold throughout the same parameter set. -/
noncomputable section
open Filter
open scoped Topology
namespace Helmholtz.Instability.P1Uniform

variable {ι : Type*} {N h f : ι → ℝ}

def PowerBound (N f : ι → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∃ L : ℕ, ∀ x, f x ≤ C*N x^L

def Semiclassical (N h f : ι → ℝ) :=
  ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∃ L : ℕ, ∀ x, h x ≤ A → f x ≤ C*N x^L

theorem PowerBound.normalize (hf : PowerBound N f) (hn : ∀ x, 1 ≤ N x)
    (x : ℕ → ι) : Bounded (fun i => (N (x i)^i)⁻¹ * f (x i)) := by
  obtain ⟨C,hC,L,h⟩ := hf
  apply bounded_of_eventually (C:=C)
  filter_upwards [eventually_ge_atTop L] with i hi
  have hp := hn (x i)
  have hu := (h (x i)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hi) hC.le)
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hp) i),mul_comm]
  exact hu

theorem uniform_threshold (hn : ∀ x, 1 ≤ N x) (hp : ∀ x, 0 < h x) (d : ℕ)
    (hs : ∀ x : ℕ → ι, Tendsto (fun i => h (x i)) atTop (𝓝 0) →
      ∃ C : ℝ, ∀ᶠ i in atTop, ((N (x i)^i)⁻¹)^d * f (x i) ≤ C) :
    Semiclassical N h f := by
  by_contra hbad
  unfold Semiclassical at hbad
  push Not at hbad
  have hb (i : ℕ) : ∃ x, h x ≤ ((i:ℝ)+1)⁻¹ ∧ ((i:ℝ)+1) * N x^(i*d) < f x :=
    hbad (i+1)⁻¹ (i+1) (by positivity) (by positivity) (i*d)
  choose x hx hh using hb
  have hN : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    hN.inv_tendsto_atTop (fun i => (hp (x i)).le) hx
  obtain ⟨C,hC⟩ := hs x ht
  obtain ⟨i,hi,hb⟩ := (hC.and (hN.eventually (eventually_gt_atTop C))).exists
  have hv := zero_lt_one.trans_le (hn (x i))
  rw [inv_pow,← pow_mul,inv_mul_le_iff₀ (pow_pos hv _),mul_comm] at hi
  exact (not_lt_of_ge hi) (lt_trans (mul_lt_mul_of_pos_right hb (pow_pos hv _)) (hh i))

#print axioms PowerBound
#print axioms Semiclassical
#print axioms PowerBound.normalize
#print axioms uniform_threshold
end Helmholtz.Instability.P1Uniform

