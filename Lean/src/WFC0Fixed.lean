import Helmholtz.MainCritical

/-! TeX 2637–2654. Choose the order before the background and generator
loss. The scale schedule can then depend on that loss, never on β. -/
noncomputable section
open Filter Set Helmholtz.Data Helmholtz.Instability
open scoped Topology
namespace Helmholtz.Critical.WFC0

theorem choose_order {p θ : ℝ} (hp : 0 < p) (ht : 0 < θ) :
    ∃ q : ℕ, 2 ≤ (q : ℝ) ∧ 1/(q : ℝ) < p ∧ p < θ*(q : ℝ) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max 2 (max (1/p) (p/θ)))
  obtain ⟨h,h'⟩ := max_lt_iff.mp hq
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h'
  refine ⟨q,h.le,?_,?_⟩
  · rw [div_lt_iff₀ (show 0 < (q:ℝ) by linarith), mul_comm]
    exact (div_lt_iff₀ hp).mp h₁
  · rw [mul_comm]
    exact (div_lt_iff₀ ht).mp h₂

theorem schedule (q L : ℕ) :
    ∃ J : ℕ → ℕ, StrictMono J ∧ ∀ j : ℕ,
      4*(q:ℝ)^2 < (J j:ℝ) ∧ 4*(L:ℝ) < (J j:ℝ) ∧
      4*((j:ℝ)+1) < (J j:ℝ) ∧ 2*(j:ℝ)*q < (J j:ℝ) := by
  refine ⟨fun j => 4*q^2 + 4*L + 4*(j+1) + 2*j*q + 1, ?_, ?_⟩
  · intro i j hij
    have ht := Nat.mul_le_mul_right q (show 2*i ≤ 2*j by omega)
    dsimp
    omega
  · intro j
    push_cast
    have h : 0 ≤ 2*(j:ℝ)*q := by positivity
    have hl : 0 ≤ (L:ℝ) := by positivity
    have hj : 0 ≤ (j:ℝ) := by positivity
    constructor
    · linarith
    constructor
    · linarith [sq_nonneg (q:ℝ)]
    constructor <;> linarith [sq_nonneg (q:ℝ)]

variable {Y : Type*} [NormedAddCommGroup Y] {M : Model Y} {ε T : ℝ}

/-- Each level uses a single upper constant for the finitely many
seminorms. Only the pre-absorption two-term analytic estimate is needed. -/
theorem fixed_from_cost (F : Forward) (n₀ : Medium) (hn₀ : admissible M ε T n₀)
    (pair : ℕ → ℕ → Twins M ε T) (q L : ℕ) {p θ : ℝ}
    (hq : 2 ≤ (q:ℝ)) (hθ : 0 < θ) (hp : 1/(q:ℝ) < p) (hp' : p < θ*q)
    (J : ℕ → ℕ)
    (hJ : ∀ j : ℕ, 4*(q:ℝ)^2 < (J j:ℝ) ∧ 4*(L:ℝ) < (J j:ℝ) ∧
      4*((j:ℝ)+1) < (J j:ℝ) ∧ 2*(j:ℝ)*q < (J j:ℝ))
    (cost : ∀ j : ℕ, ∃ (a : ℝ → ℝ) (A c C D B : ℝ),
      2*(J j:ℝ)*q < A ∧ 0 ≤ c ∧ 0 ≤ D ∧
      ∀ᶠ K : ℝ in atTop,
        let H := (⌈K⌉₊ : ℝ)
        let N := H^(1/(J j:ℝ))
        let x := pair j ⌈K⌉₊
        gap x = H^(-(1/(q:ℝ))) ∧ 0 ≤ a K ∧ a K ≤ c*H^(-(1/(q:ℝ))) ∧
        (∀ k ∈ Icc (N^2) (N^(J j:ℝ)), err F x k ≤
          C*N^(-A) + D*k*(a K)^(2*q^2+1)*N^L) ∧
        ∀ m ≤ j, max (M.cj m x.val.1 n₀) (M.cj m x.val.2 n₀) ≤
          B*H^(-(1/(q:ℝ)))*N^j) :
    admissible M ε T n₀ ∧ ∃ x : ℝ → Twins M ε T,
      (∀ m, Tendsto (fun K => max (M.cj m (x K).val.1 n₀) (M.cj m (x K).val.2 n₀))
        atTop (𝓝 0)) ∧
      ∀ β : ℝ, 0 < β → β < 1 →
        Tendsto (fun K : ℝ => gap (x K) /
          (maximum (err F (x K)) (Icc (K^β) K) ^ θ + K^(-p))) atTop atTop := by
  have hq0 : 0 < (q:ℝ) := by linarith
  refine fixed F n₀ hn₀ pair (fun j K => (⌈K⌉₊ : ℝ)^(1/(J j:ℝ)))
    hq0 hθ hp hp' ?_
  intro j
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hJ j
  obtain ⟨a,A,c,C,D,B,hA,hc,hD,h⟩ := cost j
  have hw := build_fixed_window gap (err F) (pair j) a (2*q^2+1) L
    (C := C) hq (by push_cast; ring) h₁ h₂ hA hc hD (by
      filter_upwards [h] with K hk
      exact ⟨hk.1,hk.2.1,hk.2.2.1,fun k h' =>
        ⟨norm_nonneg _,hk.2.2.2.1 k h'⟩⟩)
  filter_upwards [hw, fixed_level_threshold j (C := B) hq0 h₃ h₄,h] with K hK ht hk
  exact ⟨hK.1,ht.1,fun m hm => ⟨le_max_of_le_left (M.cj_nonneg _ _ _),
    (hk.2.2.2.2 m hm).trans ht.2⟩⟩

#print axioms choose_order
#print axioms schedule
#print axioms fixed_from_cost
end Helmholtz.Critical.WFC0
end
