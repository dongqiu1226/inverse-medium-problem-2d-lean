import Helmholtz.Uniqueness
import Helmholtz.Nontrapping

/-!
Theorem 1.1 and the consequences in lines 216–222. A uniform family of
pre-summation input estimates is required. The constants c,H,B,σ are
fixed before either medium, K, κ or δ is chosen. In the partial aperture
of frequencies the penalty changes the data term only.
-/
noncomputable section
open Set Filter Helmholtz.Data Helmholtz.Nontrapping Helmholtz2D.Radius
open scoped Topology

namespace Helmholtz.Main

/-- A family of frequency windows for the full and truncated estimates.
The full interval is a separate option even when αK < k₀. -/
def validWindow (k₀ K₀ α K κ : ℝ) : Prop :=
  K₀ ≤ K ∧ (κ = k₀ ∨ (k₀ ≤ κ ∧ κ ≤ α * K))

/-- The outstanding analytic input. In the large-Q branch it includes a
small Fourier ball, in the other branch it includes the dyadic estimates.
The formula for Q uses the original measurement tolerance in both branches. -/
def sources (S : Set Medium) (F : Forward) (b : ℕ) (s k₀ K₀ α σ c H B : ℝ) : Prop :=
  ∀ a ∈ S, ∀ z ∈ S, ∀ K κ δ : ℝ, validWindow k₀ K₀ α K κ → 0 < δ →
    onSet F (Icc κ K) δ a z →
    RecoverySources b s c H K B (radius K δ) (penalty σ κ k₀ δ)
      (energyError a z) (uniformError a z)

/-- Both data windows with a common constant. L² remainder exponent s,
supremum norm data exponent r and remainder exponent q. -/
def stabilityStatement (S : Set Medium) (F : Forward) (k₀ K₀ α σ s r q : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ z ∈ S, ∀ K κ δ : ℝ,
    validWindow k₀ K₀ α K κ → 0 < δ → onSet F (Icc κ K) δ a z →
    energyError a z ≤ C * (penalty σ κ k₀ δ + radius K δ ^ (-s)) ∧
    uniformError a z ≤ C * (penalty σ κ k₀ δ ^ r + radius K δ ^ (-q))

/-- Theorem 1.1, lines 196–200 and 208–213. -/
theorem c11 {S : Set Medium} {F : Forward} {k₀ K₀ α σ c H B : ℝ}
    (hH : 1 ≤ H) (h : sources S F 4 2 k₀ K₀ α σ c H B) :
    stabilityStatement S F k₀ K₀ α σ 2 (4/5) 2 := by
  refine ⟨rateCost c H 4, cost_pos c hH 4, ?_⟩
  intro a ha z hz K κ δ hw hd he
  exact from_sources_c11 (h a ha z hz K κ δ hw hd he)

/-- Theorem 1.1, lines 201–206 and 208–213. -/
theorem h52 {S : Set Medium} {F : Forward} {k₀ K₀ α σ c H B : ℝ}
    (hH : 1 ≤ H) (h : sources S F 3 (5/2) k₀ K₀ α σ c H B) :
    stabilityStatement S F k₀ K₀ α σ (5/2) (3/4) (3/2) := by
  refine ⟨rateCost c H 3, cost_pos c hH 3, ?_⟩
  intro a ha z hz K κ δ hw hd he
  exact from_sources_h52 (h a ha z hz K κ δ hw hd he)

theorem fixed_lower_endpoint {S : Set Medium} {F : Forward} {k₀ K₀ α σ s r q : ℝ}
    (h : stabilityStatement S F k₀ K₀ α σ s r q) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ z ∈ S, ∀ K δ : ℝ,
      K₀ ≤ K → 0 < δ → onSet F (Icc k₀ K) δ a z →
      energyError a z ≤ C * (δ + radius K δ ^ (-s)) ∧
      uniformError a z ≤ C * (δ ^ r + radius K δ ^ (-q)) := by
  obtain ⟨C, hp, est⟩ := h
  refine ⟨C, hp, ?_⟩
  intro a ha z hz K δ hk hd he
  simpa only [penalty_fixed] using est a ha z hz K k₀ δ ⟨hk, Or.inl rfl⟩ hd he

/-- The far fields agree on a nontrivial prescribed window. -/
theorem window_unique {S : Set Medium} {F : Forward} {k₀ K₀ α σ s r q K κ : ℝ}
    (h : stabilityStatement S F k₀ K₀ α σ s r q)
    (hk : 0 < K) (hs : 0 < s) (hw : validWindow k₀ K₀ α K κ)
    {a z : Medium} (ha : a ∈ S) (hz : z ∈ S) (he : ∀ k ∈ Icc κ K, F a k = F z k) :
    a.n = z.n := by
  obtain ⟨C, _, est⟩ := h
  exact Helmholtz.Uniqueness.from_window (A := Real.exp (σ * (κ - k₀))) (C := C)
    hk hs (fun δ hd hδ => (est a ha z hz K κ δ hw hd hδ).1) he

/-- Lines 218–222. Take a strictly larger tolerance first, including when
the full error vanishes. The estimate is uniform in the two media. -/
theorem all_frequencies {S : Set Medium} {F : Forward} {k₀ K₀ α σ s r q : ℝ}
    (h : stabilityStatement S F k₀ K₀ α σ s r q) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ z ∈ S, BddAbove (mismatch F a z '' Ici k₀) →
      energyError a z ≤ C * maximum (mismatch F a z) (Ici k₀) := by
  obtain ⟨C, hp, est⟩ := fixed_lower_endpoint h
  refine ⟨C, hp, ?_⟩
  intro a ha z hz hb
  let D := maximum (mismatch F a z) (Ici k₀)
  have hd (k : ℝ) (hk : k₀ ≤ k) : mismatch F a z k ≤ D :=
    le_csSup hb (mem_image_of_mem _ hk)
  have hn : 0 ≤ D := (mismatch_nonneg F a z k₀).trans (hd k₀ le_rfl)
  let δ (K : ℝ) := D + K⁻¹
  have hpos (K : ℝ) (hk : 0 < K) : 0 < δ K := add_pos_of_nonneg_of_pos hn (inv_pos.mpr hk)
  have hlim : Tendsto δ atTop (𝓝 D) := by
    simpa only [add_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_add D
  have hQ : Tendsto (fun K : ℝ => radius K (δ K)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hk
    exact radius_ge hk (hpos K hk)
  have ht := (hlim.add ((tendsto_rpow_neg_atTop hs).comp hQ)).const_mul C
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop K₀] with K hk hk₀
  exact (est a ha z hz K (δ K) hk₀ (hpos K hk)
    (fun k hmem => (hd k hmem.1).trans (le_add_of_nonneg_right (inv_pos.mpr hk).le))).1

/-- Uniqueness on any nonempty open positive frequency interval. Both
endpoints of the closed observation window are chosen strictly inside
the given interval. No continuity of the forward map is needed here. -/
theorem open_interval_unique {S : Set Medium} {F : Forward} {s r q x y : ℝ}
    (hs : 0 < s) (hx : 0 ≤ x) (hxy : x < y)
    (h : ∀ k₀ K₀ : ℝ, 0 < k₀ → k₀ < K₀ →
      ∃ σ : ℝ, stabilityStatement S F k₀ K₀ (1/2) σ s r q)
    {a z : Medium} (ha : a ∈ S) (hz : z ∈ S) (he : ∀ k ∈ Ioo x y, F a k = F z k) :
    a.n = z.n := by
  let k₀ := (2*x+y)/3
  let K₀ := (x+2*y)/3
  have hl : x < k₀ := by unfold k₀; linarith
  have hr : K₀ < y := by unfold K₀; linarith
  have hmm : k₀ < K₀ := by unfold k₀ K₀; linarith
  obtain ⟨σ, est⟩ := h k₀ K₀ (hx.trans_lt hl) hmm
  exact window_unique est ((hx.trans_lt hl).trans hmm) hs
    (show validWindow k₀ K₀ (1/2) K₀ k₀ from ⟨le_rfl, Or.inl rfl⟩) ha hz
    (fun k hk => he k ⟨hl.trans_le hk.1, hk.2.trans_lt hr⟩)

/-- The uniform-norm counterpart of the all-frequency Lipschitz
estimate. The continuity hypothesis for the power at zero is needed
because the measured supremum may vanish. -/
theorem all_frequencies_uniform {S : Set Medium} {F : Forward} {k₀ K₀ α σ s r q : ℝ}
    (h : stabilityStatement S F k₀ K₀ α σ s r q) (hr : 0 ≤ r) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ z ∈ S, BddAbove (mismatch F a z '' Ici k₀) →
      uniformError a z ≤ C * maximum (mismatch F a z) (Ici k₀) ^ r := by
  obtain ⟨C, hp, est⟩ := fixed_lower_endpoint h
  refine ⟨C, hp, ?_⟩
  intro a ha z hz hb
  let D := maximum (mismatch F a z) (Ici k₀)
  have hd (k : ℝ) (hk : k₀ ≤ k) : mismatch F a z k ≤ D :=
    le_csSup hb (mem_image_of_mem _ hk)
  have hn : 0 ≤ D := (mismatch_nonneg F a z k₀).trans (hd k₀ le_rfl)
  let δ (K : ℝ) := D + K⁻¹
  have hpos (K : ℝ) (hk : 0 < K) : 0 < δ K := add_pos_of_nonneg_of_pos hn (inv_pos.mpr hk)
  have hlim : Tendsto δ atTop (𝓝 D) := by
    simpa only [add_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_add D
  have hQ : Tendsto (fun K : ℝ => radius K (δ K)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hk
    exact radius_ge hk (hpos K hk)
  have ht := ((hlim.rpow_const (Or.inr hr)).add
    ((tendsto_rpow_neg_atTop hq).comp hQ)).const_mul C
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop K₀] with K hk hk₀
  exact (est a ha z hz K (δ K) hk₀ (hpos K hk)
    (fun k hmem => (hd k hmem.1).trans (le_add_of_nonneg_right (inv_pos.mpr hk).le))).2

#print axioms open_interval_unique
#print axioms all_frequencies_uniform

#print axioms c11
#print axioms h52
#print axioms fixed_lower_endpoint
#print axioms window_unique
#print axioms all_frequencies

end Helmholtz.Main
end
