import Helmholtz.P1S6OutgoingBasic

/-! Lemma 6.2, lines 2310–2332, 2462–2489. Class C. Strictly decreasing semiclassical sequences exhaust all large modulation parameters uniformly over arbitrary data labels. -/
noncomputable section
open Filter Topology Set
namespace Helmholtz.Instability.P1HS.Cone

theorem decreasing_subsequence {h : ℕ → ℝ} (ht : ∀ i, 0 < h i)
    (hl : Tendsto h atTop (𝓝 0)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ StrictAnti (fun i => h (f i)) := by
  have he (i : ℕ) : ∃ j, i < j ∧ h j < h i :=
    ((eventually_gt_atTop i).and (hl.eventually (gt_mem_nhds (ht i)))).exists
  choose g hg using he
  let f : ℕ → ℕ := Nat.rec 0 (fun _ j => g j)
  exact ⟨f,strictMono_nat_of_lt_succ (fun i => (hg (f i)).1),
    strictAnti_nat_of_succ_lt (fun i => (hg (f i)).2)⟩

theorem two_scales {N h : ℕ → ℝ} (hn : ∀ i, 1 ≤ N i)
    (ht : ∀ i, 0 < h i) (hs : ∀ i, h i ≤ (N i^2)⁻¹)
    (hl : Tendsto N atTop atTop) :
    Tendsto h atTop (𝓝 0) ∧ Tendsto (fun i => h i * N i) atTop (𝓝 0) := by
  have hu : Tendsto (fun i => (N i)⁻¹) atTop (𝓝 0) := hl.inv_tendsto_atTop
  have hp (i : ℕ) : 0 < N i := zero_lt_one.trans_le (hn i)
  have hv (i : ℕ) : h i * N i ≤ (N i)⁻¹ :=
    (mul_le_mul_of_nonneg_right (hs i) (hp i).le).trans_eq (by have := hp i;field_simp)
  constructor
  · exact squeeze_zero (fun i => (ht i).le)
      (fun i => (le_mul_of_one_le_right (ht i).le (hn i)).trans (hv i)) hu
  exact squeeze_zero (fun i => mul_nonneg (ht i).le (hp i).le) hv hu

theorem uniform_rapid {ι X : Type} [NormedAddCommGroup X] (N h : ι → ℝ) (f : ι → X)
    (hn : ∀ i, 1 ≤ N i) (ht : ∀ i, 0 < h i) (hs : ∀ i, h i ≤ (N i ^ 2)⁻¹)
    (hseq : ∀ s : ℕ → ι, StrictAnti (fun i => h (s i)) → Tendsto (fun i => N (s i)) atTop atTop →
      Tendsto (fun i => h (s i)) atTop (𝓝 0) →
      Tendsto (fun i => h (s i) * N (s i)) atTop (𝓝 0) →
      Negligible (fun i => h (s i)) (fun i => f (s i))) (j : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ i, R ≤ N i → ‖f i‖ ≤ R * h i^j := by
  by_contra! hf
  have hh (n : ℕ) := hf (n+1) (le_add_of_nonneg_left (Nat.cast_nonneg n) : (1:ℝ) ≤ n+1)
  choose s h₁ h₂ using hh
  have hN : Tendsto (fun n => N (s n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (h₁ n))
      tendsto_natCast_atTop_atTop
  obtain ⟨h₃,h₄⟩ := two_scales (h:=fun n => h (s n)) (fun n => hn (s n))
    (fun n => ht (s n)) (fun n => hs (s n)) hN
  obtain ⟨g,hg,hg'⟩ := decreasing_subsequence (fun n => ht (s n)) h₃
  have h₅ := hg.tendsto_atTop
  obtain ⟨C,hC⟩ := hseq (fun n => s (g n)) hg' (hN.comp h₅) (h₃.comp h₅) (h₄.comp h₅) j
  have hv : Tendsto (fun n => (g n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h₅
  obtain ⟨n,hx,hy⟩ := (hC.and (hv.eventually (eventually_ge_atTop C))).exists
  exact (h₂ (g n)).not_ge (hx.trans (mul_le_mul_of_nonneg_right (by linarith)
    (pow_nonneg (ht (s (g n))).le j)))

#print axioms decreasing_subsequence
#print axioms two_scales
#print axioms uniform_rapid
end Helmholtz.Instability.P1HS.Cone

