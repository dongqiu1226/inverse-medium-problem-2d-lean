import Mathlib

/-!
# High-frequency instability and the concentration construction

Line references are to the source/main.tex snapshot with SHA-256 prefix cfca6635.
No propagation or geodesic ray transform result is asserted here. The inputs of each
conditional result specify what is still required from the analysis.
-/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate

namespace Helmholtz.Instability

/-! ## Fixed-order parameters and absorption (2600–2614) -/

/-- r is √R. The two exponents are both strictly below -r, after the
expansion order has been fixed independently of J. -/
theorem parameter_gaps {r J L A : ℝ} (hr : 2 ≤ r)
    (hJ : 4*r^2 < J) (hL : 4*L < J) (hA : 2*J*r < A) :
    3/J < 1/r ∧ 2/J < 1/(2*r^2) ∧ -A/J < -r ∧
      1 - (2*r^2+1)/r + L/J < -r := by
  have hr0 : 0 < r := by linarith
  have hJ0 : 0 < J := by nlinarith
  constructor
  · rw [div_lt_div_iff₀ hJ0 hr0]
    nlinarith
  constructor
  · rw [div_lt_div_iff₀ hJ0 (by positivity)]
    linarith
  constructor
  · rw [div_lt_iff₀ hJ0]
    nlinarith
  · have hl : L/J < 1/4 := (div_lt_iff₀ hJ0).mpr (by linarith)
    have hd : 2*r < (2*r^2+1)/r := (lt_div_iff₀ hr0).mpr (by nlinarith)
    linarith

/-- For H = ceil K and K ≥ 2 one has K ≤ H ≤ 2K ≤ K². -/
theorem ceiling_control {K : ℝ} (hK : 2 ≤ K) :
    K ≤ (⌈K⌉₊ : ℝ) ∧ (⌈K⌉₊ : ℝ) ≤ 2*K ∧ 2*K ≤ K^2 := by
  have hc := Nat.ceil_lt_add_one (show 0 ≤ K by linarith)
  exact ⟨Nat.le_ceil K, by linarith, by nlinarith⟩

/-- The two-scale cutoff and the upper edge k ≤ N^J. -/
theorem scale_bounds {K J r : ℝ} (hK : 2 ≤ K) (hr : 2 ≤ r) (hJ : 4*r^2 < J) :
    let N := (⌈K⌉₊ : ℝ) ^ (1/J)
    N^2 ≤ K^(1/r^2 : ℝ) ∧ K ≤ N^J := by
  have hk : 0 < K := by linarith
  have hj : 0 < J := by nlinarith
  have hr0 : 0 < r := by linarith
  have hc := ceiling_control hK
  have hh : 0 < (⌈K⌉₊ : ℝ) := hk.trans_le hc.1
  dsimp only
  constructor
  · have he : (⌈K⌉₊ : ℝ) ^ (1/J) ≤ (K^(2:ℝ)) ^ (1/J) := by
      apply Real.rpow_le_rpow hh.le _ (by positivity)
      norm_num
      exact hc.2.1.trans hc.2.2
    refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
    rw [← Real.rpow_mul hk.le, ← Real.rpow_mul_natCast hk.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    push_cast
    have h : 4 / J < 1/r^2 := by
      rw [div_lt_div_iff₀ hj (by positivity)]
      linarith
    exact le_trans (le_of_eq (by ring : 2 * (1 / J) * 2 = 4 / J)) h.le
  · rw [← Real.rpow_mul hh.le, one_div, inv_mul_cancel₀ hj.ne', Real.rpow_one]
    exact hc.1

/-- Absorb arbitrary fixed constants once both powers have a strict gap. -/
theorem eventually_two_powers (C D : ℝ) {x y r : ℝ}
    (hx : x < -r) (hy : y < -r) :
    ∀ᶠ H : ℝ in atTop, C * H^x + D * H^y ≤ H^(-r) := by
  have tx : Tendsto (fun H : ℝ => H^(x+r)) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (show 0 < -(x+r) by linarith)
  have ty : Tendsto (fun H : ℝ => H^(y+r)) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (show 0 < -(y+r) by linarith)
  have ht : Tendsto (fun H : ℝ => C * H^(x+r) + D * H^(y+r)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (tx.const_mul C).add (ty.const_mul D)
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds zero_lt_one)] with H hp h
  change C * H^(x+r) + D * H^(y+r) < 1 at h
  rw [Real.rpow_add hp, Real.rpow_add hp] at h
  rw [Real.rpow_neg hp.le, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  linarith

/-- Lines 2597–2614. c bounds the inverse normalization factor 1/(2 ‖Q_N‖).
All thresholds are chosen after J and A. Error estimates may vary with K. -/
theorem fixed_order_decay (m L : ℕ) {r J A c C D : ℝ}
    (hr : 2 ≤ r) (hm : (m : ℝ) = 2*r^2+1) (hJ : 4*r^2 < J)
    (hL : 4*(L : ℝ) < J) (hA : 2*J*r < A) (hc : 0 ≤ c)
    (hD : 0 ≤ D) :
    ∀ᶠ K : ℝ in atTop,
      let H := (⌈K⌉₊ : ℝ)
      let N := H ^ (1/J)
      ∀ a k e : ℝ, 0 ≤ a → a ≤ c * H^(-(1/r)) → 0 ≤ k → k ≤ K →
        e ≤ C * N^(-A) + D * k * a^m * N^L → e ≤ K^(-r) := by
  have hr0 : 0 < r := by linarith
  have gaps := parameter_gaps hr hJ hL hA
  have ht := eventually_two_powers C (D * c^m) gaps.2.2.1 gaps.2.2.2
  have htH : Tendsto (fun K : ℝ => (⌈K⌉₊ : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun K => Nat.le_ceil K) tendsto_id
  filter_upwards [eventually_ge_atTop (2 : ℝ), htH.eventually ht] with K hk h
  let H := (⌈K⌉₊ : ℝ)
  let N := H ^ (1/J)
  have hk0 : 0 < K := by linarith
  have hkH : K ≤ H := Nat.le_ceil K
  have hh : 0 < H := hk0.trans_le hkH
  have hn : 0 < N := Real.rpow_pos_of_pos hh _
  dsimp only
  intro a k e ha ha' hb hb' he
  have hN : N^(-A) = H^(-A/J) := by
    unfold N
    rw [← Real.rpow_mul hh.le]
    congr 1
    ring
  have hp : D * k * a^m * N^L ≤ D * H * (c * H^(-(1/r)))^m * N^L := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (hb'.trans hkH) hD) (pow_le_pow_left₀ ha ha' _)
      (pow_nonneg ha _) (by positivity)) (pow_nonneg hn.le _)
  have hy : D * H * (c * H^(-(1/r)))^m * N^L =
      D * c^m * H^(1 - (2*r^2+1)/r + (L:ℝ)/J) := by
    unfold N
    rw [mul_pow, ← Real.rpow_mul_natCast hh.le, ← Real.rpow_mul_natCast hh.le, hm]
    rw [show 1 - (2*r^2+1)/r + (L:ℝ)/J =
      1 + (-(1/r))*(2*r^2+1) + (1/J)*(L:ℝ) by ring]
    rw [Real.rpow_add hh, Real.rpow_add hh, Real.rpow_one]
    ring
  change e ≤ C * N^(-A) + D * k * a^m * N^L at he
  rw [hN] at he
  exact he.trans <| (add_le_add le_rfl (hp.trans_eq hy)).trans <|
    le_trans h (Real.rpow_le_rpow_of_nonpos hk0 hkH (neg_nonpos.mpr hr0.le))

/-! ## One family for all frequency windows (2616–2655) -/

/-- A largest admissible level. This single function can be selected before
introducing any of p, D or β. It need not be monotone. -/
theorem choose_levels (q : ℕ → ℝ → Prop) (hq : ∀ n, ∀ᶠ K in atTop, q n K) :
    ∃ j : ℝ → ℕ, Tendsto j atTop atTop ∧ (∀ K, j K ≤ ⌊K⌋₊) ∧
      ∀ᶠ K in atTop, q (j K) K := by
  classical
  let j := fun K : ℝ => Nat.findGreatest (fun n => q n K) ⌊K⌋₊
  refine ⟨j, tendsto_atTop.2 ?_, fun K => Nat.findGreatest_le _, ?_⟩
  · intro n
    filter_upwards [eventually_ge_atTop (n : ℝ), hq n] with K hk hn
    exact Nat.le_findGreatest (P := fun m => q m K) (Nat.le_floor hk) hn
  · filter_upwards [hq 0] with K h
    exact Nat.findGreatest_spec (P := fun m => q m K) (Nat.zero_le _) h

/-- Finite levels on bounded K-intervals together with a single limit
point give norm compactness, without any assumption of continuity in K. -/
theorem compact_diagonal {Y : Type*} [TopologicalSpace Y]
    (u : ℕ → ℕ → Y) (j : ℝ → ℕ) (hj : ∀ K, j K ≤ ⌊K⌋₊) (y : Y)
    (hu : Tendsto (fun K : ℝ => u (j K) ⌈K⌉₊) atTop (𝓝 y)) :
    IsCompact (insert y (Set.range (fun K : ℝ => u (j K) ⌈K⌉₊))) := by
  classical
  let f := fun K : ℝ => u (j K) ⌈K⌉₊
  have hf : ∀ A : ℝ, (f '' Iic A).Finite := by
    intro A
    let s := (Finset.range (⌊A⌋₊+1)).product (Finset.range (⌈A⌉₊+1))
    have h := s.finite_toSet.image (fun p : ℕ × ℕ => u p.1 p.2)
    apply h.subset
    rintro _ ⟨K, hK, rfl⟩
    refine ⟨(j K, ⌈K⌉₊), ?_, rfl⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hj K).trans (Nat.floor_le_floor hK))),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le_ceil hK))⟩
  change IsCompact (insert y (Set.range f))
  apply isCompact_of_finite_subcover
  intro ι U ho hU
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU (Set.mem_insert y _))
  have htail : ∀ᶠ K in atTop, f K ∈ U i := hu ((ho i).mem_nhds hi)
  obtain ⟨A, hA⟩ := eventually_atTop.mp htail
  have cover : f '' Iic A ⊆ ⋃ t, U t := by
    rintro _ ⟨K, _, rfl⟩
    exact hU (Set.mem_insert_of_mem _ (Set.mem_range_self K))
  obtain ⟨s, hs⟩ := (hf A).isCompact.elim_finite_subcover U ho cover
  refine ⟨insert i s, ?_⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | ⟨K, rfl⟩
  · exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hi⟩
  · rcases le_total A K with h | h
    · exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hA K h⟩
    · obtain ⟨t, ht, hmem⟩ := Set.mem_iUnion₂.mp (hs ⟨K, h, rfl⟩)
      exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_insert_of_mem ht, hmem⟩

section Window
variable {X : Type*}

/-- X is a type of pairs. gap is their L² separation, err the nonnegative
one-frequency data error, and r = √R. -/
structure FixedWindow (gap : X → ℝ) (err : X → ℝ → ℝ) (x : X) (K N r : ℝ) : Prop where
  separation : gap x = (⌈K⌉₊ : ℝ)^(-(1/r))
  nonneg : ∀ k ∈ Icc (N^2) K, 0 ≤ err x k
  bound : ∀ k ∈ Icc (N^2) K, err x k ≤ K^(-r)

/-- Build (2611–2614) from the two-term upper bound (2597), uniformly
over all admissible frequencies. The analytic input still includes the
construction of media and the bound itself. -/
theorem build_fixed_window (gap : X → ℝ) (err : X → ℝ → ℝ)
    (x : ℕ → X) (a : ℝ → ℝ) (m L : ℕ) {r J A c C D : ℝ}
    (hr : 2 ≤ r) (hm : (m : ℝ) = 2*r^2+1) (hJ : 4*r^2 < J)
    (hL : 4*(L : ℝ) < J) (hA : 2*J*r < A) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (input : ∀ᶠ K : ℝ in atTop,
      let H := (⌈K⌉₊ : ℝ)
      let N := H ^ (1/J)
      gap (x ⌈K⌉₊) = H^(-(1/r)) ∧ 0 ≤ a K ∧ a K ≤ c * H^(-(1/r)) ∧
      ∀ k ∈ Icc (N^2) (N^J), 0 ≤ err (x ⌈K⌉₊) k ∧
        err (x ⌈K⌉₊) k ≤ C * N^(-A) + D * k * (a K)^m * N^L) :
    ∀ᶠ K : ℝ in atTop,
      let N := (⌈K⌉₊ : ℝ) ^ (1/J)
      FixedWindow gap err (x ⌈K⌉₊) K N r ∧ N^2 ≤ K^(1/r^2 : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), input,
    fixed_order_decay m L hr hm hJ hL hA hc hD] with K hk h hd
  obtain ⟨hgap, ha, ha', he⟩ := h
  obtain ⟨hl, hu⟩ := scale_bounds hk hr hJ
  refine ⟨⟨hgap, ?_, ?_⟩, hl⟩
  · intro k hkk
    exact (he k ⟨hkk.1, hkk.2.trans hu⟩).1
  · intro k hkk
    exact hd (a K) k _ ha ha' ((sq_nonneg _).trans hkk.1) hkk.2
      (he k ⟨hkk.1, hkk.2.trans hu⟩).2

def windowError (err : X → ℝ → ℝ) (x : X) (K β : ℝ) : ℝ :=
  sSup (err x '' Icc (K^β) K)

/-- Passing to the supremum on the smaller interval requires boundedness
and nonemptiness. No continuity of the data is used. -/
theorem window_subset {gap : X → ℝ} {err : X → ℝ → ℝ} {x : X} {K N r β : ℝ}
    (h : FixedWindow gap err x K N r) (hk : 1 ≤ K) (hb : β ≤ 1)
    (hN : N^2 ≤ K^β) :
    0 ≤ windowError err x K β ∧ windowError err x K β ≤ K^(-r) := by
  have hu : K^β ≤ K := by simpa using Real.rpow_le_rpow_of_exponent_le hk hb
  have he : err x K ∈ err x '' Icc (K^β) K := ⟨K, ⟨hu, le_rfl⟩, rfl⟩
  have bound : ∀ z ∈ err x '' Icc (K^β) K, z ≤ K^(-r) := by
    rintro _ ⟨k, hkk, rfl⟩
    exact h.bound k ⟨hN.trans hkk.1, hkk.2⟩
  exact ⟨(h.nonneg K ⟨hN.trans hu, le_rfl⟩).trans (le_csSup ⟨_, bound⟩ he),
    csSup_le ⟨_, he⟩ bound⟩

/-- Precise asymptotic claims of (313–315) and (2625), for the same pairs. -/
def CriticalRates (gap : X → ℝ) (err : X → ℝ → ℝ) (x : ℝ → X) (N : ℝ → ℝ) : Prop :=
  (∀ p : ℝ, 0 < p → Tendsto (fun K : ℝ => K^p * gap (x K)) atTop atTop) ∧
  (∀ D β : ℝ, 0 < D → 0 < β → β < 1 →
    Tendsto (fun K : ℝ => K^D * windowError err (x K) K β) atTop (𝓝 0)) ∧
  Tendsto N atTop atTop ∧ Tendsto (fun K => Real.log (N K) / Real.log K) atTop (𝓝 0) ∧
  (∀ β : ℝ, 0 < β → β < 1 → ∀ᶠ K in atTop,
    BddAbove (err (x K) '' Icc (K^β) K) ∧ ∀ k ∈ Icc (K^β) K, 0 ≤ err (x K) k)

/-- The order may grow arbitrarily slowly. For K ≥ 2 we use ceil K ≤ K²,
so a single fixed exponent p/2 suffices in the lower comparison. -/
theorem critical_limits {gap : X → ℝ} {err : X → ℝ → ℝ}
    {x : ℝ → X} {N r : ℝ → ℝ} (hr : Tendsto r atTop atTop)
    (ready : ∀ᶠ K in atTop, FixedWindow gap err (x K) K (N K) (r K) ∧
      2 ≤ r K ∧ r K ≤ N K ∧ N K ^ 2 ≤ K^(1/(r K)^2 : ℝ)) :
    CriticalRates gap err x N := by
  have hn : Tendsto N atTop atTop :=
    tendsto_atTop_mono' atTop (ready.mono (fun _ h => h.2.2.1)) hr
  have hi : Tendsto (fun K => 1/(r K)^2) atTop (𝓝 0) := by
    simpa [one_div] using (hr.inv_tendsto_atTop.pow 2)
  refine ⟨?_, ?_, hn, ?_, ?_⟩
  · intro p hp
    refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (show 0 < p/2 by linarith))
    filter_upwards [ready, eventually_ge_atTop (2 : ℝ),
      hr.eventually (eventually_ge_atTop (4/p))] with K h hk hrk
    have hk0 : 0 < K := by linarith
    have hr0 : 0 < r K := by linarith [h.2.1]
    have hc := ceiling_control hk
    have hgap : -(p/2) ≤ (2 : ℝ) * (-(1/r K)) := by
      have h' := (div_le_iff₀ hp).mp hrk
      have h'' : 1/(r K) ≤ p/4 := (div_le_iff₀ hr0).mpr (by nlinarith)
      linarith
    have hs : K^(-(p/2)) ≤ gap (x K) := by
      rw [h.1.separation]
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ K) hgap).trans ?_
      rw [Real.rpow_mul hk0.le]
      apply Real.rpow_le_rpow_of_nonpos (hk0.trans_le hc.1)
      · norm_num
        exact hc.2.1.trans hc.2.2
      · exact neg_nonpos.mpr (by positivity)
    calc
      K^(p/2) = K^p * K^(-(p/2)) := by rw [← Real.rpow_add hk0, show p+ -(p/2) = p/2 by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hk0.le _)
  · intro D β _ hβ hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_neg_atTop (show (0:ℝ) < 1 by norm_num)) ?_ ?_
    · filter_upwards [ready, eventually_ge_atTop (1 : ℝ),
        hi.eventually (gt_mem_nhds hβ)] with K h hk hβ'
      change 1/(r K)^2 < β at hβ'
      have hc := h.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hk (le_of_lt hβ'))
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hk) _)
        (window_subset h.1 hk hb.le hc).1
    · filter_upwards [ready, eventually_ge_atTop (1 : ℝ), hi.eventually (gt_mem_nhds hβ),
        hr.eventually (eventually_ge_atTop (D+1))] with K h hk hβ' hd
      change 1/(r K)^2 < β at hβ'
      have hc := h.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hk (le_of_lt hβ'))
      have hk0 : 0 < K := zero_lt_one.trans_le hk
      refine (mul_le_mul_of_nonneg_left (window_subset h.1 hk hb.le hc).2
        (Real.rpow_nonneg hk0.le D)).trans ?_
      rw [← Real.rpow_add hk0]
      exact Real.rpow_le_rpow_of_exponent_le hk (by linarith)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
    · filter_upwards [ready, eventually_gt_atTop (1 : ℝ)] with K h hk
      exact div_nonneg (Real.log_nonneg (by linarith [h.2.1, h.2.2.1])) (Real.log_pos hk).le
    · filter_upwards [ready, eventually_gt_atTop (1 : ℝ)] with K h hk
      have hN : 1 ≤ N K := by linarith [h.2.1, h.2.2.1]
      have hlog := Real.log_le_log (zero_lt_one.trans_le hN)
        ((show N K ≤ N K^2 by nlinarith).trans h.2.2.2)
      rw [Real.log_rpow (zero_lt_one.trans hk)] at hlog
      exact (div_le_iff₀ (Real.log_pos hk)).mpr hlog
  · intro β hβ _
    filter_upwards [ready, eventually_ge_atTop (1 : ℝ),
      hi.eventually (gt_mem_nhds hβ)] with K h hk hβ'
    change 1/(r K)^2 < β at hβ'
    have hc := h.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hk hβ'.le)
    refine ⟨⟨K^(-(r K)), ?_⟩, ?_⟩
    · rintro _ ⟨k, hkk, rfl⟩
      exact h.1.bound k ⟨hc.trans hkk.1, hkk.2⟩
    · intro k hkk
      exact h.1.nonneg k ⟨hc.trans hkk.1, hkk.2⟩

/-- Line 324. Eventually the whole detection annulus is below the
measurement window. The scale may vary discontinuously with K. -/
theorem detection_below_window {gap : X → ℝ} {err : X → ℝ → ℝ}
    {x : ℝ → X} {N : ℝ → ℝ} (rates : CriticalRates gap err x N)
    {β b : ℝ} (hβ : 0 < β) :
    ∀ᶠ K : ℝ in atTop, b * N K < K^β := by
  have hβ' : 0 < β / 2 := by linarith
  filter_upwards [eventually_gt_atTop (1:ℝ), rates.2.2.1.eventually (eventually_gt_atTop 0),
    rates.2.2.2.1.eventually (gt_mem_nhds hβ'),
    (tendsto_rpow_atTop hβ').eventually (eventually_gt_atTop b)] with K hk hn hl hb
  have hk0 := zero_lt_one.trans hk
  change 0 < N K at hn
  change Real.log (N K) / Real.log K < β/2 at hl
  change b < K^(β/2) at hb
  have hN : N K < K^(β/2) := by
    apply (Real.log_lt_log_iff hn (Real.rpow_pos_of_pos hk0 _)).mp
    rw [Real.log_rpow hk0]
    exact (div_lt_iff₀ (Real.log_pos hk)).mp hl
  calc
    _ < K^(β/2) * N K := mul_lt_mul_of_pos_right hb hn
    _ < K^(β/2) * K^(β/2) := mul_lt_mul_of_pos_left hN (Real.rpow_pos_of_pos hk0 _)
    _ = K^β := by rw [← Real.rpow_add hk0, add_halves]

/-- Lines 2616–2625. Abstract medium pairs have two contrasts u and v in
the normed Sobolev space Y. Only the fixed-order inputs are assumed.
A bounded set of K uses only finitely many pairs, via the ceiling choice. -/
theorem critical_diagonal {Y : Type*} [NormedAddCommGroup Y]
    (gap : X → ℝ) (err : X → ℝ → ℝ) (u v : X → Y)
    (pair : ℕ → ℕ → X) (scale : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) (ε : ℝ)
    (ready : ∀ j : ℕ, ∀ᶠ K : ℝ in atTop,
      let x := pair j ⌈K⌉₊
      let N := scale j K
      (FixedWindow gap err x K N (r j) ∧ 2 ≤ r j ∧ r j ≤ N ∧ N^2 ≤ K^(1/(r j)^2 : ℝ)) ∧
      ‖u x‖ ≤ ε * (1/2 : ℝ)^j ∧ ‖v x‖ ≤ ε * (1/2 : ℝ)^j) :
    ∃ (x : ℝ → X) (N : ℝ → ℝ), CriticalRates gap err x N ∧
      Tendsto (fun K => u (x K)) atTop (𝓝 0) ∧ Tendsto (fun K => v (x K)) atTop (𝓝 0) ∧
      IsCompact (insert (0 : Y) (Set.range (fun K => u (x K))) ∪
                 insert (0 : Y) (Set.range (fun K => v (x K)))) := by
  obtain ⟨j, hj, hfloor, h⟩ := choose_levels _ ready
  let x := fun K : ℝ => pair (j K) ⌈K⌉₊
  let N := fun K : ℝ => scale (j K) K
  have hgeo : Tendsto (fun K => ε * (1/2 : ℝ)^(j K)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hj
    simpa only [Function.comp_def, mul_zero] using ht.const_mul ε
  have tend : ∀ w : X → Y, (∀ᶠ K in atTop, ‖w (x K)‖ ≤ ε * (1/2 : ℝ)^(j K)) →
      Tendsto (fun K => w (x K)) atTop (𝓝 0) := by
    intro w hw
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hw, hgeo.eventually (gt_mem_nhds hδ)] with K h1 h2
    rw [dist_zero_right]
    exact h1.trans_lt h2
  have hu := tend u (h.mono (fun _ h' => h'.2.1))
  have hv := tend v (h.mono (fun _ h' => h'.2.2))
  exact ⟨x, N, critical_limits (hr.comp hj) (h.mono (fun _ h' => h'.1)), hu, hv,
    (compact_diagonal (fun i m => u (pair i m)) j hfloor 0 hu).union
      (compact_diagonal (fun i m => v (pair i m)) j hfloor 0 hv)⟩

/-- Lines 2628–2634. h = 3/(2N). No invertibility of a cutoff is assumed.
The inequality is also valid for zero contrast. -/
theorem detect_lower_band {N C gap data : ℝ} (hN : 0 < N) (hC : 0 < C) (hg : 0 ≤ gap)
    (hsmall : C * (3/(2*N))^(1/4 : ℝ) ≤ 1/4)
    (hblock : gap / 2 ≤ C * Real.sqrt (3/(2*N)) * data +
      C * (3/(2*N))^(1/4 : ℝ) * gap) :
    1/(4*C*Real.sqrt (3/2)) * Real.sqrt N * gap ≤ data := by
  have ht : gap / 4 ≤ C * Real.sqrt (3/(2*N)) * data := by
    linarith [mul_le_mul_of_nonneg_right hsmall hg]
  have hs : Real.sqrt (3/(2*N)) * Real.sqrt N = Real.sqrt (3/2) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_eq_mul_div]
    congr 1
    field_simp
  have h := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg N)
  have h1 : Real.sqrt N * gap ≤ data * (4*C*Real.sqrt (3/2)) := by
    rw [← hs]
    linarith
  calc
    _ = Real.sqrt N * gap / (4*C*Real.sqrt (3/2)) := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr h1

/-- Line 2654. Unlike the variable-order argument, the factor from the
ceiling must be kept when 1/r is close to p. -/
theorem quotient_limit {gap : X → ℝ} {err : X → ℝ → ℝ}
    {x : ℝ → X} {N : ℝ → ℝ} {r p θ β : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hp : 1/r < p) (hp' : p < θ*r) (hb : β ≤ 1)
    (ready : ∀ᶠ K in atTop, FixedWindow gap err (x K) K (N K) r ∧ N K ^ 2 ≤ K^β) :
    Tendsto (fun K : ℝ => gap (x K) / (windowError err (x K) K β ^ θ + K^(-p)))
      atTop atTop := by
  have hs : 0 < p - 1/r := sub_pos.mpr hp
  have hc : 0 < (2:ℝ)^(-(1/r)) / 2 := by positivity
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop hs).const_mul_atTop hc)
  filter_upwards [ready, eventually_ge_atTop (2 : ℝ)] with K h hk
  have hk1 : 1 ≤ K := by linarith
  have hk0 : 0 < K := by linarith
  have he := window_subset h.1 hk1 hb h.2
  have heθ : windowError err (x K) K β ^ θ ≤ K^(-p) := by
    refine (Real.rpow_le_rpow he.1 he.2 hθ.le).trans ?_
    rw [← Real.rpow_mul hk0.le]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by nlinarith)
  have he0 := Real.rpow_nonneg he.1 θ
  have hden : 0 < windowError err (x K) K β ^ θ + K^(-p) :=
    add_pos_of_nonneg_of_pos he0 (Real.rpow_pos_of_pos hk0 _)
  have hsep : (2*K)^(-(1/r)) ≤ gap (x K) := by
    rw [h.1.separation]
    exact Real.rpow_le_rpow_of_nonpos (hk0.trans_le (ceiling_control hk).1)
      (ceiling_control hk).2.1 (by simp only [neg_nonpos]; positivity)
  apply (le_div_iff₀ hden).mpr
  refine (mul_le_mul_of_nonneg_left (add_le_add heθ le_rfl) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) hsep
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hk0.le]
  calc
    _ = (2:ℝ)^(-(1/r)) * (K^(p-1/r) * K^(-p)) := by ring
    _ = _ := by rw [← Real.rpow_add hk0, show p-1/r + -p = -(1/r) by ring]

/-- Lines 2637–2655. r (and hence the background) may depend on p and θ.
The selected pair does not depend on β. seminorm m measures the order-m
deviation of both media from this single background. -/
theorem fixed_background (gap : X → ℝ) (err : X → ℝ → ℝ) (seminorm : ℕ → X → ℝ)
    (pair : ℕ → ℕ → X) (scale : ℕ → ℝ → ℝ) {r p θ : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hp : 1/r < p) (hp' : p < θ*r)
    (ready : ∀ j : ℕ, ∀ᶠ K : ℝ in atTop,
      let x := pair j ⌈K⌉₊
      let N := scale j K
      FixedWindow gap err x K N r ∧ N^2 ≤ K^(1/((j:ℝ)+1)) ∧
        ∀ m ≤ j, 0 ≤ seminorm m x ∧ seminorm m x ≤ (1/2:ℝ)^j) :
    ∃ x : ℝ → X, (∀ m, Tendsto (fun K => seminorm m (x K)) atTop (𝓝 0)) ∧
      ∀ β : ℝ, 0 < β → β < 1 →
        Tendsto (fun K : ℝ => gap (x K) / (windowError err (x K) K β ^ θ + K^(-p)))
          atTop atTop := by
  obtain ⟨j, hj, _, h⟩ := choose_levels _ ready
  let x := fun K : ℝ => pair (j K) ⌈K⌉₊
  refine ⟨x, ?_, ?_⟩
  · intro m
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hj
    have hsm : ∀ᶠ K in atTop, 0 ≤ seminorm m (x K) ∧ seminorm m (x K) ≤ (1/2:ℝ)^(j K) := by
      filter_upwards [h, hj.eventually (eventually_ge_atTop m)] with K hk hm
      exact hk.2.2 m hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (hsm.mono fun _ hh => hh.1) (hsm.mono fun _ hh => hh.2)
  · intro β hβ hb
    have ht : Tendsto (fun K => (j K : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun K => le_add_of_nonneg_right zero_le_one)
        (tendsto_natCast_atTop_atTop.comp hj)
    apply quotient_limit (N := fun K => scale (j K) K) hr hθ hp hp' hb.le
    filter_upwards [h, eventually_ge_atTop (1 : ℝ),
      ht.eventually (eventually_ge_atTop (1/β))] with K hk hK hjK
    have hl : 1/((j K:ℝ)+1) ≤ β := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < (j K:ℝ)+1)).mpr
      rw [mul_comm]
      exact (div_le_iff₀ hβ).mp hjK
    exact ⟨hk.1, hk.2.1.trans (Real.rpow_le_rpow_of_exponent_le hK hl)⟩

/-- Lines 326–333. No uniform algebraic estimate on this family. We
may take D=p/θ because the scaled error actually tends to zero. -/
theorem no_window_rate {gap : X → ℝ} {err : X → ℝ → ℝ}
    {x : ℝ → X} {N : ℝ → ℝ} (rates : CriticalRates gap err x N)
    {p θ β C : ℝ} (hp : 0 < p) (hθ : 0 < θ) (hb : 0 < β) (hb' : β < 1) (hC : 0 ≤ C) :
    ¬ (∀ᶠ K : ℝ in atTop, gap (x K) ≤ C * (windowError err (x K) K β ^ θ + K^(-p))) := by
  intro rate
  have hn : ∀ᶠ K : ℝ in atTop, 0 ≤ windowError err (x K) K β := by
    filter_upwards [eventually_ge_atTop (1:ℝ), rates.2.2.2.2 β hb hb'] with K hk h
    have hu : K^β ≤ K := by simpa using Real.rpow_le_rpow_of_exponent_le hk hb'.le
    have hK : K ∈ Icc (K^β) K := ⟨hu, le_rfl⟩
    exact (h.2 K hK).trans (le_csSup h.1 (mem_image_of_mem _ hK))
  have ha := (rates.1 p hp).eventually (eventually_gt_atTop (2*C))
  have he := (rates.2.1 (p/θ) β (by positivity) hb hb').eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨K, hk, hpos, hgap, hdata, hrate⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and (hn.and (ha.and (he.and rate)))).exists
  change 2*C < K^p * gap (x K) at hgap
  change K^(p/θ) * windowError err (x K) K β < 1 at hdata
  have hbnd : K^p * windowError err (x K) K β ^ θ ≤ 1 := by
    have h := Real.rpow_le_one (mul_nonneg (Real.rpow_nonneg hk.le _) hpos) hdata.le hθ.le
    rw [Real.mul_rpow (Real.rpow_nonneg hk.le _) hpos, ← Real.rpow_mul hk.le,
      div_mul_cancel₀ _ hθ.ne'] at h
    exact h
  have heq : K^p * K^(-p) = 1 := by rw [← Real.rpow_add hk, add_neg_cancel, Real.rpow_zero]
  have hupper : K^p * gap (x K) ≤ 2*C := by
    refine (mul_le_mul_of_nonneg_left hrate (Real.rpow_nonneg hk.le _)).trans ?_
    calc
      _ = C * (K^p * windowError err (x K) K β ^ θ + K^p * K^(-p)) := by ring
      _ ≤ C * (1+1) := mul_le_mul_of_nonneg_left (add_le_add hbnd heq.le) hC
      _ = _ := by ring
  exact hgap.not_ge hupper

/-- Lines 326–333. Passing to a smaller observation set also rules out
an algebraic rate. Keep a nonempty set and a finite upper bound before
using the conditionally complete real supremum. -/
theorem no_subwindow_rate {gap : X → ℝ} {err : X → ℝ → ℝ}
    {x : ℝ → X} {N : ℝ → ℝ} (rates : CriticalRates gap err x N)
    {p θ β C : ℝ} (hp : 0 < p) (hθ : 0 < θ) (hb : 0 < β) (hb' : β < 1) (hC : 0 ≤ C)
    (I : ℝ → Set ℝ) (hi : ∀ᶠ K in atTop, (I K).Nonempty ∧ I K ⊆ Icc (K^β) K) :
    ¬ (∀ᶠ K : ℝ in atTop, gap (x K) ≤ C * (sSup (err (x K) '' I K) ^ θ + K^(-p))) := by
  intro rate
  apply no_window_rate rates hp hθ hb hb' hC
  filter_upwards [hi, rate, rates.2.2.2.2 β hb hb'] with K hI hrate h
  have hsub : err (x K) '' I K ⊆ err (x K) '' Icc (K^β) K := image_mono hI.2
  obtain ⟨k, hk⟩ := hI.1
  have hnonneg : 0 ≤ sSup (err (x K) '' I K) :=
    (h.2 k (hI.2 hk)).trans (le_csSup (h.1.mono hsub) (mem_image_of_mem _ hk))
  have hle : sSup (err (x K) '' I K) ≤ windowError err (x K) K β :=
    csSup_le (hI.1.image _) (fun _ hz => le_csSup h.1 (hsub hz))
  exact hrate.trans (mul_le_mul_of_nonneg_left
    (add_le_add (Real.rpow_le_rpow hnonneg hle hθ.le) le_rfl) hC)

theorem no_half_band_rate {gap : X → ℝ} {err : X → ℝ → ℝ}
    {x : ℝ → X} {N : ℝ → ℝ} (rates : CriticalRates gap err x N)
    {p θ C : ℝ} (hp : 0 < p) (hθ : 0 < θ) (hC : 0 ≤ C) :
    ¬ (∀ᶠ K : ℝ in atTop, gap (x K) ≤
      C * (sSup (err (x K) '' Icc (K/2) K) ^ θ + K^(-p))) := by
  apply no_subwindow_rate rates hp hθ (show (0:ℝ) < 1/2 by norm_num)
    (by norm_num) hC (fun K => Icc (K/2) K)
  filter_upwards [eventually_ge_atTop (4:ℝ)] with K hk
  have hle : K^(1/2:ℝ) ≤ K/2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  exact ⟨⟨K, by linarith, le_rfl⟩, fun _ h => ⟨hle.trans h.1, h.2⟩⟩

end Window

/-- A common estimate for the amplitude restriction and convergence of the
C^j seminorms, with the ceiling handled before taking the limit. -/
theorem vanishing_power {J r ε : ℝ} (m : ℕ) (C : ℝ)
    (hgap : (m:ℝ)/J < 1/r) (hε : 0 < ε) :
    ∀ᶠ K : ℝ in atTop,
      let U := (⌈K⌉₊ : ℝ)
      C * U^(-(1/r)) * (U^(1/J))^m ≤ ε := by
  have ht : Tendsto (fun K : ℝ => (⌈K⌉₊ : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun K => Nat.le_ceil K) tendsto_id
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hgap)).comp ht
  have hlim : Tendsto (fun K : ℝ => C * (⌈K⌉₊ : ℝ)^(-(1/r - (m:ℝ)/J))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using h.const_mul C
  filter_upwards [eventually_gt_atTop (0:ℝ), hlim.eventually (gt_mem_nhds hε)] with K hk hl
  have hu := hk.trans_le (Nat.le_ceil K)
  dsimp only
  rw [← Real.rpow_mul_natCast hu.le, mul_assoc, ← Real.rpow_add hu,
    show -(1/r) + 1/J * (m:ℝ) = -(1/r - (m:ℝ)/J) by ring]
  exact le_of_lt hl

/-- Lines 2640–2649. J may grow with j while r is fixed. This uses
the separate constraint J > 4(j+1) rather than the one for r². -/
theorem fixed_level_threshold (j : ℕ) {J r C : ℝ} (hr : 0 < r)
    (hJ : 4*((j:ℝ)+1) < J) (hjr : 2*(j:ℝ)*r < J) :
    ∀ᶠ K : ℝ in atTop,
      let U := (⌈K⌉₊ : ℝ)
      let N := U^(1/J)
      N^2 ≤ K^(1/((j:ℝ)+1)) ∧ C * U^(-(1/r)) * N^j ≤ (1/2:ℝ)^j := by
  have hj0 : 0 ≤ (j:ℝ) := by positivity
  have hJ0 : 0 < J := by linarith
  have hgap : (j:ℝ)/J < 1/r := by
    rw [div_lt_div_iff₀ hJ0 hr]
    nlinarith [mul_nonneg hj0 hr.le]
  filter_upwards [eventually_ge_atTop (2:ℝ),
    vanishing_power j C hgap (show 0 < (1/2:ℝ)^j by positivity)] with K hk hv
  refine ⟨?_, hv⟩
  have hkc := ceiling_control hk
  have hk0 : 0 < K := by linarith
  have hu := hk0.trans_le hkc.1
  have hle : (⌈K⌉₊ : ℝ) ^ (1/J) ≤ (K^(2:ℝ)) ^ (1/J) := by
    apply Real.rpow_le_rpow hu.le _ (by positivity)
    norm_num
    exact hkc.2.1.trans hkc.2.2
  refine (pow_le_pow_left₀ (by positivity) hle 2).trans ?_
  rw [← Real.rpow_mul hk0.le, ← Real.rpow_mul_natCast hk0.le]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ K)
  push_cast
  have hh : 4/J < 1/((j:ℝ)+1) := by
    rw [div_lt_div_iff₀ hJ0 (by positivity)]
    linarith
  exact le_trans (le_of_eq (by ring : 2 * (1 / J) * 2 = 4 / J)) hh.le

#print axioms parameter_gaps
#print axioms ceiling_control
#print axioms scale_bounds
#print axioms eventually_two_powers
#print axioms fixed_order_decay
#print axioms choose_levels
#print axioms compact_diagonal
#print axioms build_fixed_window
#print axioms window_subset
#print axioms critical_limits
#print axioms detection_below_window
#print axioms critical_diagonal
#print axioms detect_lower_band
#print axioms quotient_limit
#print axioms fixed_background
#print axioms no_window_rate
#print axioms no_subwindow_rate
#print axioms no_half_band_rate
#print axioms vanishing_power
#print axioms fixed_level_threshold

end Helmholtz.Instability

end
