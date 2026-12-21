import Helmholtz.MainCritical

/-! TeX 2616–2634. The block constant is chosen after the compact
family, so the threshold used to define a level never depends on it. -/
noncomputable section
open Filter Set Helmholtz.Data Helmholtz.Instability
open scoped Topology
namespace Helmholtz.Critical.WFC0
variable {Y : Type*} [NormedAddCommGroup Y] {M : Model Y} {ε T : ℝ}

theorem absorb {N : ℝ → ℝ} (hn : Tendsto N atTop atTop) (C : ℝ) :
    ∀ᶠ K in atTop, C * (3/(2*N K))^(1/4 : ℝ) ≤ 1/4 := by
  have h : Tendsto (fun K => (3:ℝ)/(2*N K)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hn.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have ht := (h.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/4))).const_mul C
  rw [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0), mul_zero] at ht
  exact ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/4))

/-- P records the lower Fourier mass condition for the same pair and
scale. The proof of the block estimate belongs to the common analysis. -/
theorem after_compact (F : Forward) (P : Twins M ε T → ℝ → Prop)
    (hfree : small M ε M.free ∧ rays M T M.free)
    (pair : ℕ → ℕ → Twins M ε T) (scale : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop atTop)
    (ready : ∀ i : ℕ, ∀ᶠ K : ℝ in atTop,
      let x := pair i ⌈K⌉₊
      let N := scale i K
      (FixedWindow gap (err F) x K N (r i) ∧ 2 ≤ r i ∧ r i ≤ N ∧ N^2 ≤ K^(1/(r i)^2 : ℝ)) ∧
      ‖M.contrast x.val.1‖ ≤ ε * (1/2 : ℝ)^i ∧ ‖M.contrast x.val.2‖ ≤ ε * (1/2 : ℝ)^i ∧
      P x N)
    (block : ∀ S : Set Medium, M.free ∈ S → (∀ n ∈ S, small M ε n ∧ rays M T n) →
      IsCompact (M.contrast '' S) → ∃ a b C N₀ : ℝ, 0 < a ∧ a < b ∧ 0 < C ∧
        ∀ x : Twins M ε T, x.val.1 ∈ S → x.val.2 ∈ S →
          ∀ N ≥ N₀, P x N → blockAt F a b C x N) :
    ∃ (x : ℝ → Twins M ε T) (N : ℝ → ℝ),
      M.free ∈ family x ∧ (∀ n ∈ family x, small M ε n ∧ rays M T n) ∧
      (∀ K, (x K).val.1 ∈ family x ∧ (x K).val.2 ∈ family x ∧
        M.conjugate (x K).val.1 ∧ M.conjugate (x K).val.2) ∧
      IsCompact (M.contrast '' family x) ∧
      Tendsto (fun K => M.contrast (x K).val.1) atTop (𝓝 0) ∧
      Tendsto (fun K => M.contrast (x K).val.2) atTop (𝓝 0) ∧
      CriticalRates gap (err F) x N ∧
      (∀ p θ β C : ℝ, 0 < p → 0 < θ → 0 < β → β < 1 → 0 ≤ C →
        (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
          energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (Icc (K^β) K) ^ θ + K^(-p)))) ∧
        (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
          energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (band K) ^ θ + K^(-p))))) ∧
      ∃ l u c : ℝ, 0 < l ∧ l < u ∧ 0 < c ∧ ∀ᶠ K in atTop,
        c * Real.sqrt (N K) * gap (x K) ≤
          maximum (err F (x K)) (Icc (l*N K) (u*N K)) := by
  obtain ⟨j, hj, hjfloor, h⟩ := choose_levels _ ready
  let x (K : ℝ) := pair (j K) ⌈K⌉₊
  let N (K : ℝ) := scale (j K) K
  have geom : Tendsto (fun K => ε * (1/2 : ℝ)^(j K)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hj
    simpa only [Function.comp_def, mul_zero] using ht.const_mul ε
  have conv (f : Twins M ε T → Y)
      (hf : ∀ᶠ K in atTop, ‖f (x K)‖ ≤ ε * (1/2 : ℝ)^(j K)) :
      Tendsto (fun K => f (x K)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [hf, geom.eventually (gt_mem_nhds hd)] with K hk hδ
    rw [dist_zero_right]
    exact hk.trans_lt hδ
  have h₁ := conv (fun p => M.contrast p.val.1) (h.mono (fun _ hx => hx.2.1))
  have h₂ := conv (fun p => M.contrast p.val.2) (h.mono (fun _ hx => hx.2.2.1))
  have compact₁ := compact_diagonal (fun i m => M.contrast (pair i m).val.1) j hjfloor 0 h₁
  have compact₂ := compact_diagonal (fun i m => M.contrast (pair i m).val.2) j hjfloor 0 h₂
  have cp : IsCompact (M.contrast '' family x) := by
    rw [family, image_insert_eq, M.free_zero, image_union, ← range_comp, ← range_comp]
    have union : ∀ A B : Set Y, insert (0 : Y) (A ∪ B) = insert 0 A ∪ insert 0 B := by
      intro A B
      ext z
      simp only [mem_insert_iff, mem_union]
      tauto
    rw [union]
    exact compact₁.union compact₂
  obtain ⟨hf, hs, hm⟩ := family_properties (x := x) hfree
  have rates : CriticalRates gap (err F) x N :=
    critical_limits (hr.comp hj) (h.mono (fun _ hx => hx.1))
  obtain ⟨a,b,C,N₀,ha,hab,hc,hblock⟩ := block (family x) hf hs cp
  have hn := rates.2.2.1
  refine ⟨x,N,hf,hs,hm,cp,h₁,h₂,rates,fun _ _ _ _ hp ht hb hb' hC =>
    no_family_rate rates hp ht hb hb' hC,a,b,1/(4*C*Real.sqrt (3/2)),ha,hab,by positivity,?_⟩
  filter_upwards [h, absorb hn C, hn.eventually (eventually_ge_atTop N₀),
    hn.eventually (eventually_gt_atTop 0)] with K hk hsmall hN hpos
  exact detect_lower_band hpos hc (norm_nonneg _) hsmall
    (hblock (x K) (hm K).1 (hm K).2.1 (N K) hN hk.2.2.2).2

#print axioms absorb
#print axioms after_compact
end Helmholtz.Critical.WFC0
end
