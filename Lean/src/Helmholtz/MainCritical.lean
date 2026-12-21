import Helmholtz.Data
import Helmholtz.InstabilityRates

/-!
Theorem 1.3 and Corollary 1.1. This is the diagonal and compactness part
of the construction for *actual pairs* of media. A model supplies the
Sobolev realization, C^j distances and geometric data. Realization of the
fixed-order jets by scatterers and the block estimate remain inputs.
-/
noncomputable section
open Filter Set Helmholtz.Data Helmholtz.Instability
open scoped Topology ContDiff

namespace Helmholtz.Critical

variable {Y : Type*} [NormedAddCommGroup Y]

/-- The intended Y is H^{5/2}(ℝ²), contrast represents n−1, and cj is
the C^j distance. Each curve in unitRay has the entire real line as domain. -/
structure Model (Y : Type*) [NormedAddCommGroup Y] where
  free : Medium
  free_eq : ∀ x, free.n x = 1
  contrast : Medium → Y
  free_zero : contrast free = 0
  cj : ℕ → Medium → Medium → ℝ
  cj_nonneg : ∀ j a b, 0 ≤ cj j a b
  unitRay : Medium → (ℝ → Plane) → Prop
  conjugate : Medium → Prop

def small (M : Model Y) (ε : ℝ) (n : Medium) : Prop :=
  ContDiff ℝ ∞ n.n ∧ tsupport (fun x => n.n x - 1) ⊆ Metric.ball 0 (1/2 : ℝ) ∧
  (∀ x, 1/2 < n.n x ∧ n.n x ≤ 1 ∧ 1 ≤ 2 * n.n x + fderiv ℝ n.n x x) ∧
  ‖M.contrast n‖ + M.cj 1 n M.free < ε

/-- Bounded escape time is shared by all rays starting inside the unit disk. -/
def rays (M : Model Y) (T : ℝ) (n : Medium) : Prop :=
  ∀ γ : ℝ → Plane, M.unitRay n γ →
    Topology.IsEmbedding γ ∧ (‖γ 0‖ ≤ 1 → ∀ t : ℝ, T ≤ |t| → 1 < ‖γ t‖)

def admissible (M : Model Y) (ε T : ℝ) (n : Medium) : Prop :=
  small M ε n ∧ rays M T n ∧ M.conjugate n

abbrev Twins (M : Model Y) (ε T : ℝ) :=
  {p : Medium × Medium // admissible M ε T p.1 ∧ admissible M ε T p.2}

variable {M : Model Y} {ε T : ℝ}

def gap (p : Twins M ε T) := energyError p.val.1 p.val.2
def err (F : Forward) (p : Twins M ε T) := mismatch F p.val.1 p.val.2

def family (x : ℝ → Twins M ε T) : Set Medium :=
  insert M.free (range (fun K => (x K).val.1) ∪ range (fun K => (x K).val.2))

theorem family_properties {x : ℝ → Twins M ε T}
    (hfree : small M ε M.free ∧ rays M T M.free) :
    M.free ∈ family x ∧ (∀ n ∈ family x, small M ε n ∧ rays M T n) ∧
    (∀ K, (x K).val.1 ∈ family x ∧ (x K).val.2 ∈ family x ∧
      M.conjugate (x K).val.1 ∧ M.conjugate (x K).val.2) := by
  refine ⟨mem_insert _ _, ?_, ?_⟩
  · intro n hn
    rcases hn with rfl | ⟨K, rfl⟩ | ⟨K, rfl⟩
    · exact hfree
    · exact ⟨(x K).property.1.1, (x K).property.1.2.1⟩
    · exact ⟨(x K).property.2.1, (x K).property.2.2.1⟩
  · intro K
    exact ⟨Or.inr (Or.inl ⟨K, rfl⟩), Or.inr (Or.inr ⟨K, rfl⟩),
      (x K).property.1.2.2, (x K).property.2.2.2⟩

/-- Sufficient block input for detection, before absorbing h^{1/4}. -/
def blockAt (F : Forward) (a b C : ℝ) (p : Twins M ε T) (N : ℝ) : Prop :=
  BddAbove (err F p '' Icc (a*N) (b*N)) ∧
  gap p / 2 ≤ C * Real.sqrt (3/(2*N)) * maximum (err F p) (Icc (a*N) (b*N)) +
    C * (3/(2*N)) ^ (1/4 : ℝ) * gap p

/-- Lines 2616–2634. All powers, frequency exponents, lower detection
and compactness refer to the same diagonal choice of media. -/
theorem critical (F : Forward) {a b C : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < C)
    (hfree : small M ε M.free ∧ rays M T M.free)
    (pair : ℕ → ℕ → Twins M ε T) (scale : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop atTop)
    (ready : ∀ i : ℕ, ∀ᶠ K : ℝ in atTop,
      let x := pair i ⌈K⌉₊
      let N := scale i K
      (FixedWindow gap (err F) x K N (r i) ∧ 2 ≤ r i ∧ r i ≤ N ∧ N^2 ≤ K^(1/(r i)^2 : ℝ)) ∧
      ‖M.contrast x.val.1‖ ≤ ε * (1/2 : ℝ)^i ∧ ‖M.contrast x.val.2‖ ≤ ε * (1/2 : ℝ)^i ∧
      C * (3/(2*N))^(1/4 : ℝ) ≤ 1/4 ∧ blockAt F a b C x N) :
    ∃ (x : ℝ → Twins M ε T) (N : ℝ → ℝ),
      M.free ∈ family x ∧ (∀ n ∈ family x, small M ε n ∧ rays M T n) ∧
      (∀ K, (x K).val.1 ∈ family x ∧ (x K).val.2 ∈ family x ∧
        M.conjugate (x K).val.1 ∧ M.conjugate (x K).val.2) ∧
      IsCompact (M.contrast '' family x) ∧
      Tendsto (fun K => M.contrast (x K).val.1) atTop (𝓝 0) ∧
      Tendsto (fun K => M.contrast (x K).val.2) atTop (𝓝 0) ∧
      CriticalRates gap (err F) x N ∧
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
  refine ⟨x, N, hf, hs, hm, cp, h₁, h₂, critical_limits (hr.comp hj)
    (h.mono (fun _ hx => hx.1)), a, b, 1/(4*C*Real.sqrt (3/2)), ha, hab, by positivity, ?_⟩
  filter_upwards [h] with K hk
  have hn : 0 < N K := (by norm_num : (0:ℝ) < 2).trans_le (hk.1.2.1.trans hk.1.2.2.1)
  exact detect_lower_band hn hc (norm_nonneg _) hk.2.2.2.1 hk.2.2.2.2.2

/-- Lines 324–333 for the actual family returned by critical. Both
nonexistence statements concern a bound for *all* medium pairs in the
family. Its failure is witnessed by the same selected pairs. -/
theorem no_family_rate {F : Forward} {x : ℝ → Twins M ε T} {N : ℝ → ℝ}
    (rates : CriticalRates gap (err F) x N)
    {p θ β C : ℝ} (hp : 0 < p) (hθ : 0 < θ) (hb : 0 < β) (hb' : β < 1) (hC : 0 ≤ C) :
    (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
      energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (Icc (K^β) K) ^ θ + K^(-p)))) ∧
    (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
      energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (band K) ^ θ + K^(-p)))) := by
  have mem (K : ℝ) : (x K).val.1 ∈ family x ∧ (x K).val.2 ∈ family x :=
    ⟨Or.inr (Or.inl ⟨K, rfl⟩), Or.inr (Or.inr ⟨K, rfl⟩)⟩
  constructor
  · intro h
    apply no_window_rate rates hp hθ hb hb' hC
    filter_upwards [h] with K hk
    exact hk _ (mem K).1 _ (mem K).2
  · intro h
    apply no_half_band_rate rates hp hθ hC
    filter_upwards [h] with K hk
    exact hk _ (mem K).1 _ (mem K).2

/-- The actual detecting interval for the same diagonal scales is
eventually disjoint from every fixed positive power window. -/
theorem detection_disjoint {F : Forward} {x : ℝ → Twins M ε T} {N : ℝ → ℝ}
    (rates : CriticalRates gap (err F) x N) {β : ℝ} (hβ : 0 < β) (a b : ℝ) :
    ∀ᶠ K : ℝ in atTop, Disjoint (Icc (a * N K) (b * N K)) (Icc (K^β) K) := by
  filter_upwards [detection_below_window rates (b := b) hβ] with K hk
  exact Set.disjoint_left.mpr fun _ hi hj => hk.not_ge (hj.1.trans hi.2)

/-- Fixed background, lines 2637–2654. Convergence in every C^m seminorm
is encoded by the maximum of the two distances. -/
theorem fixed (F : Forward) (n₀ : Medium) (hn₀ : admissible M ε T n₀)
    (pair : ℕ → ℕ → Twins M ε T) (scale : ℕ → ℝ → ℝ) {r p θ : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hp : 1/r < p) (hp' : p < θ*r)
    (ready : ∀ i : ℕ, ∀ᶠ K : ℝ in atTop,
      let x := pair i ⌈K⌉₊
      let N := scale i K
      FixedWindow gap (err F) x K N r ∧ N^2 ≤ K^(1/((i:ℝ)+1)) ∧
        ∀ m ≤ i, 0 ≤ max (M.cj m x.val.1 n₀) (M.cj m x.val.2 n₀) ∧
          max (M.cj m x.val.1 n₀) (M.cj m x.val.2 n₀) ≤ (1/2:ℝ)^i) :
    admissible M ε T n₀ ∧ ∃ x : ℝ → Twins M ε T,
      (∀ m, Tendsto (fun K => max (M.cj m (x K).val.1 n₀) (M.cj m (x K).val.2 n₀))
        atTop (𝓝 0)) ∧
      ∀ β : ℝ, 0 < β → β < 1 →
        Tendsto (fun K : ℝ => gap (x K) /
          (maximum (err F (x K)) (Icc (K^β) K) ^ θ + K^(-p))) atTop atTop := by
  exact ⟨hn₀, fixed_background gap (err F)
    (fun m x => max (M.cj m x.val.1 n₀) (M.cj m x.val.2 n₀))
    pair scale hr hθ hp hp' ready⟩

#print axioms family_properties
#print axioms critical
#print axioms no_family_rate
#print axioms detection_disjoint
#print axioms fixed

end Helmholtz.Critical
end
