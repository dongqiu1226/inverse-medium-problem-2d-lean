import Helmholtz.P1S6Inversion

/-! Section 6. Uniform inversion for a cone indexed simultaneously by frequencies and points. -/
noncomputable section
open scoped ContDiff Real FourierTransform
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ι ι' : Type*} {k v : ι → ℝ} {d : ℕ}

abbrev Samples (k : ι → ℝ) (a b : ℝ) := {p : ι × ℝ // p.2 ∈ band a b (k p.1)}

theorem Growth.reindex (h : Growth k d v) (p : ι' → ι) :
    Growth (fun x => k (p x)) d (fun x => v (p x)) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  exact ⟨fun x => h.nonneg _,C,hC,fun x => hb _⟩

theorem Rapid.reindex (h : Rapid k v) (p : ι' → ι) :
    Rapid (fun x => k (p x)) (fun x => v (p x)) :=
  fun n => (h n).reindex p

theorem Rapid.add {u : ι → ℝ} (hu : Rapid k u) (hv : Rapid k v) :
    Rapid k (fun i => u i + v i) := by
  intro n
  simp_rw [mul_add]
  exact (hu n).add (hv n)

theorem Rapid.mono {u : ι → ℝ} (hu : Rapid k u) (hk : ∀ i, 1 ≤ k i)
    (hv : ∀ i, 0 ≤ v i) (hh : ∀ i, v i ≤ u i) : Rapid k v := by
  intro n
  have hx (i) : 0 ≤ k i^n := pow_nonneg (by linarith [hk i]) _
  exact (hu n).mono (fun i => mul_nonneg (hx i) (hv i))
    (fun i => mul_le_mul_of_nonneg_left (hh i) (hx i))

theorem invert_rapid {a b : ℝ} {u : ι → ℝ → ℂ} (x : ι → ℝ)
    (hk : ∀ i, 1 ≤ k i) (hab : a ≤ b) (hu : ∀ i, Test (u i))
    (ht : Rapid k (fun i => leakage a b (k i) (u i)))
    (h : Rapid (fun p : Samples k a b => k p.1.1) (fun p => ‖𝓕 (u p.1.1) p.1.2‖)) :
    Rapid k (fun i => ‖u i (x i)‖) := by
  intro n
  obtain ⟨C,hC,hb⟩ := (h (n+1)).bound
  have hc : 0 ≤ (b-a)/(2*π)*C :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity)) hC
  refine ((Growth.constant k hc).add (ht n)).mono
    (fun i => mul_nonneg (pow_nonneg (by linarith [hk i]) _) (norm_nonneg _)) (fun i => ?_)
  have hi : 0 < k i := by linarith [hk i]
  have he (r : ℝ) (hr : r ∈ band a b (k i)) : ‖𝓕 (u i) r‖ ≤ C/(k i)^(n+1) := by
    rw [le_div_iff₀ (pow_pos hi _),mul_comm]
    simpa using hb ⟨(i,r),hr⟩
  have hh := mul_le_mul_of_nonneg_left ((hu i).band_invert (x i) hab hi.le he)
    (pow_nonneg hi.le n)
  rw [mul_add] at hh
  have hv : k i^n * ((b-a)/(2*π)*k i*(C/k i^(n+1))) = (b-a)/(2*π)*C := by
    rw [pow_succ]
    field_simp
  rwa [hv] at hh

#print axioms Growth.reindex
#print axioms Rapid.reindex
#print axioms Rapid.add
#print axioms Rapid.mono
#print axioms invert_rapid
end Helmholtz.Instability.P1Strip
