import UnifiedData

/-! The constants in Theorem 1.1 depend on the physical family, not
on how the two representatives of its measured far fields were chosen.
On a positive window each of the two fields may be realized separately. -/
noncomputable section
namespace Helmholtz.Main
open Set Filter
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple.Diff.Regularization (differentiableMedia Agrees)
open Helmholtz.Nontrapping (penalty)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz2D.Radius (radius)
set_option maxHeartbeats 2800000

variable {S : Set Medium} {m n : Medium} {F G H : Forward} {s r q : ℝ}

structure UniformRates (S : Set Medium) (s r q : ℝ) : Prop where
  fixed : ∀ k K₀ : ℝ, 0 < k → k < K₀ →
    ∃ C > (0:ℝ), ∀ m ∈ S, ∀ n ∈ S, ∀ G H : Forward,
    ForwardProblem {m} G → ForwardProblem {n} H →
    ∀ K δ : ℝ, K₀ ≤ K → 0 < δ → maximum (observedError G H m n) (Icc k K) ≤ δ →
      energyError m n ≤ C * (δ + radius K δ ^ (-s)) ∧
      uniformError m n ≤ C * (δ ^ r + radius K δ ^ (-q))
  moving : ∀ k K₀ α : ℝ, 0 < k → k < K₀ → 0 < α → α < 1 →
    ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧ ∀ m ∈ S, ∀ n ∈ S, ∀ G H : Forward,
    ForwardProblem {m} G → ForwardProblem {n} H →
    ∀ K κ δ : ℝ, K₀ ≤ K → k ≤ κ → κ ≤ α*K → 0 < δ →
      maximum (observedError G H m n) (Icc κ K) ≤ δ →
      energyError m n ≤ C * (penalty σ κ k δ + radius K δ ^ (-s)) ∧
      uniformError m n ≤ C * (penalty σ κ k δ ^ r + radius K δ ^ (-q))
  full : ∀ k : ℝ, 0 < k → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ m ∈ S, ∀ n ∈ S, ∀ G H : Forward, ForwardProblem {m} G → ForwardProblem {n} H →
      BddAbove (observedError G H m n '' Ici k) ∧
      energyError m n ≤ C * maximum (observedError G H m n) (Ici k) ∧
      uniformError m n ≤ D * maximum (observedError G H m n) (Ici k) ^ r
  unique : ∀ x y : ℝ, 0 ≤ x → x < y → ∀ m ∈ S, ∀ n ∈ S, ∀ G H : Forward,
    ForwardProblem {m} G → ForwardProblem {n} H →
    (∀ k ∈ Ioo x y, G m k = H n k) → m = n

theorem Paper.at_medium (P : Paper F) (h : PaperRates S F s r q) (hm : m ∈ S)
    (g : ForwardProblem {m} G) {k : ℝ} (hk : 0 < k) : F m k = G m k := by
  obtain ⟨_,_,_,_,_,reg,_⟩ := h.geometry
  exact P.reading (reg m hm).1 g (mem_singleton m) hk

theorem observed_image_of_readings
    (readings : ∀ m ∈ S, ∀ G : Forward, ForwardProblem {m} G →
      ∀ k : ℝ, 0 < k → F m k = G m k)
    (hm : m ∈ S) (hn : n ∈ S) (g : ForwardProblem {m} G) (t : ForwardProblem {n} H)
    {I : Set ℝ} (hi : I ⊆ Ioi 0) :
    mismatch F m n '' I = observedError G H m n '' I := by
  have agree (k) (hk : k ∈ I) : mismatch F m n k = observedError G H m n k := by
    rw [mismatch,observedError,readings m hm G g k (hi hk),readings n hn H t k (hi hk)]
  ext v
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k,hk,(agree k hk).symm⟩
  rintro ⟨k,hk,rfl⟩
  exact ⟨k,hk,agree k hk⟩

theorem Paper.observed_image (P : Paper F) (h : PaperRates S F s r q)
    (hm : m ∈ S) (hn : n ∈ S) (g : ForwardProblem {m} G) (t : ForwardProblem {n} H)
    {I : Set ℝ} (hi : I ⊆ Ioi 0) :
    mismatch F m n '' I = observedError G H m n '' I :=
  observed_image_of_readings (F := F) (fun _ hx _ f _ hk => P.at_medium h hx f hk)
    hm hn g t hi

/-- Only pointwise agreement of the forward readings is needed here.
In particular the argument is independent of Sections 5 and 6. -/
theorem PaperRates.uniform_of_readings (h : PaperRates S F s r q)
    (readings : ∀ m ∈ S, ∀ G : Forward, ForwardProblem {m} G →
      ∀ k : ℝ, 0 < k → F m k = G m k) :
    UniformRates S s r q := by
  constructor
  · intro k K₀ hk hK
    obtain ⟨C,hC,est⟩ := h.fixed hk hK
    refine ⟨C,hC,?_⟩
    intro m hm n hn G H g t K δ ht hd hdata
    apply est m hm n hn K δ ht hd
    have hi : Icc k K ⊆ Ioi 0 := fun _ hx => hk.trans_le hx.1
    unfold Data.maximum at hdata ⊢
    rw [observed_image_of_readings readings hm hn g t hi]
    exact hdata
  · intro k K₀ α hk hK ha hu
    obtain ⟨σ,hs,C,hC,est⟩ := h.moving hk hK ha hu
    refine ⟨σ,C,hs,hC,?_⟩
    intro m hm n hn G H g t K κ δ ht hl hr hd hdata
    apply est m hm n hn K κ δ ht hl hr hd
    have hi : Icc κ K ⊆ Ioi 0 := fun _ hx => (hk.trans_le hl).trans_le hx.1
    unfold Data.maximum at hdata ⊢
    rw [observed_image_of_readings readings hm hn g t hi]
    exact hdata
  · intro k hk
    obtain ⟨⟨C,hC,est⟩,⟨D,hD,sup⟩⟩ := h.full hk
    refine ⟨C,D,hC,hD,?_⟩
    intro m hm n hn G H g t
    have hi : Ici k ⊆ Ioi 0 := fun _ hx => hk.trans_le hx
    simp only [Data.maximum,← observed_image_of_readings readings hm hn g t hi]
    exact ⟨h.finite k hk m hm n hn,est m hm n hn,sup m hm n hn⟩
  intro x y hx hy m hm n hn G H g t eq
  apply P1S5Prior.medium_eq
  apply h.estimates.unique x y hx hy m hm n hn
  intro k hk
  have hp := hx.trans_lt hk.1
  rw [readings m hm G g k hp,readings n hn H t k hp]
  exact eq k hk

theorem Paper.uniform_rates (P : Paper F) (h : PaperRates S F s r q) :
    UniformRates S s r q :=
  h.uniform_of_readings (fun _ hx _ f _ hk => P.at_medium h hx f hk)

def UniformNontrapping :=
  ∀ (S : Set Medium) (a b M : ℝ), 0 < a →
    (∀ n ∈ S, ∀ x, a ≤ n.n x ∧ n.n x ≤ b) → Escapes S → 0 ≤ M →
      ((∀ n ∈ S, C11 M n) → UniformRates S 2 (4/5) 2) ∧
      ((∀ n ∈ S, Sobolev (5/2) M n) → UniformRates S (5/2) (3/4) (3/2))

theorem Paper.uniform_nontrapping (P : Paper F) : UniformNontrapping := by
  intro S a b M ha hb he hM
  obtain ⟨c,t⟩ := P.nontrapping S a b M ha hb he hM
  exact ⟨fun hp => P.uniform_rates (c hp),fun hp => P.uniform_rates (t hp)⟩

#print axioms Paper.uniform_rates
#print axioms Paper.uniform_nontrapping
end Helmholtz.Main
end
