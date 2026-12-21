import UnifiedObservations

/-! Corollary 1.1. The background is selected before β and the choices of
representatives. The two measurements may be realized independently at
each K. The matrix formula uses one angular kernel throughout. -/
noncomputable section
namespace Helmholtz.Main
open Set Filter MeasureTheory
open scoped Topology ContDiff Real
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple.Diff.Regularization (differentiableMedia)
open Helmholtz.Instability.P1HS
open Helmholtz.Instability.P1HS.Cone.Manuscript (hsSize)
open Helmholtz.Critical Helmholtz.Critical.WFC0
open Angular
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 3600000
variable {ε p θ : ℝ} {F : Forward} {L : KernelFamily}

/-- The constant medium need not be conjugate. The fixed background is. -/
def fixedSet (n₀ : Medium) (x : ℝ → Pair ε) : Set Medium :=
  insert n₀ (range (fun K => (x K).val.1) ∪ range (fun K => (x K).val.2))

def fixedMaterial (m : Medium) (h : admissible actual ε 5 m) : Angular.Material :=
  ⟨m,h.1.1.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)⟩

def fixedHS (L : KernelFamily) {ι : Type} (b : HilbertBasis ι ℂ (Waves arc))
    (x : Pair ε) (I : Set ℝ) :=
  sSup {v : ℝ | ∃ k : Angular.Frequency, k.val ∈ I ∧
    ‖alpha k.val‖ * hsSize b
      (scatteringMatrix L (fixedMaterial x.val.1 x.property.1) k -
       scatteringMatrix L (fixedMaterial x.val.2 x.property.2) k) = v}

def FixedReadings (ε p θ : ℝ) (F : Forward) (L : KernelFamily) : Prop :=
  ∃ (n₀ : Medium) (x : ℝ → Pair ε),
    (∀ n ∈ fixedSet n₀ x, admissible actual ε 5 n) ∧
    ForwardProblem (fixedSet n₀ x) F ∧
    (∀ j, Tendsto (fun K => max (cj j (x K).val.1 n₀) (cj j (x K).val.2 n₀))
      atTop (𝓝 0)) ∧
    ∀ β : ℝ, 0 < β → β < 1 →
      (∀ G H : ℝ → Forward,
        (∀ K, ForwardProblem {(x K).val.1} (G K)) →
        (∀ K, ForwardProblem {(x K).val.2} (H K)) →
          Tendsto (fun K : ℝ => gap (x K) /
            (maximum (observedError (G K) (H K) (x K).val.1 (x K).val.2)
              (Icc (K^β) K) ^ θ + K^(-p))) atTop atTop) ∧
      ∀ {ι : Type} (b : HilbertBasis ι ℂ (Waves arc)),
        Tendsto (fun K : ℝ => gap (x K) /
          (fixedHS L b (x K) (Icc (K^β) K) ^ θ + K^(-p))) atTop atTop

theorem Unified.fixed_readings (u : Unified F L) (he : 0 < ε)
    (hp : 0 < p) (ht : 0 < θ) : FixedReadings ε p θ F L := by
  have r := u.sectionOne.results
  obtain ⟨n₀,h₀,x,hx,rate⟩ := (r.critical ε he).2.2 p θ hp ht
  have ha : ∀ n ∈ fixedSet n₀ x, admissible actual ε 5 n := by
    rintro n (rfl | (⟨K,rfl⟩ | ⟨K,rfl⟩))
    · exact h₀
    · exact (x K).property.1
    · exact (x K).property.2
  refine ⟨n₀,x,ha,fun n hn => r.physical n (fixedMaterial n (ha n hn)).property,hx,?_⟩
  intro β hb hu
  constructor
  · intro G H g h
    refine (rate β hb hu).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    have eq : maximum (err F (x K)) (Icc (K^β) K) =
        maximum (observedError (G K) (H K) (x K).val.1 (x K).val.2) (Icc (K^β) K) := by
      unfold maximum
      apply congrArg sSup
      apply Set.image_congr
      intro k hk
      exact r.compare_readings (fixedMaterial _ (x K).property.1).property
        (fixedMaterial _ (x K).property.2).property (g K) (mem_singleton _)
        (h K) (mem_singleton _) ((Real.rpow_pos_of_pos hK β).trans_le hk.1)
    exact congrArg (fun z : ℝ => gap (x K) / (z ^ θ + K^(-p))) eq
  intro ι b
  refine (rate β hb hu).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  let m := fixedMaterial _ (x K).property.1
  let n := fixedMaterial _ (x K).property.2
  have pos : Icc (K^β) K ⊆ Ioi (0:ℝ) :=
    fun _ hk => (Real.rpow_pos_of_pos hK β).trans_le hk.1
  exact congrArg (fun z : ℝ => gap (x K) / (z ^ θ + K^(-p)))
    (u.window r.physical r.physical m n m.property n.property pos b)

theorem FixedReadings.corollary (h : FixedReadings ε p θ F L) :
    Corollary ε p θ F := by
  obtain ⟨n₀,x,ha,hF,hx,rate⟩ := h
  refine ⟨n₀,ha n₀ (mem_insert _ _),x,hx,?_⟩
  intro β hb hu
  refine (rate β hb hu).1 (fun _ => F) (fun _ => F) ?_ ?_
  · intro K n hn
    rw [mem_singleton_iff.mp hn]
    exact hF _ (Or.inr (Or.inl ⟨K,rfl⟩))
  · intro K n hn
    rw [mem_singleton_iff.mp hn]
    exact hF _ (Or.inr (Or.inr ⟨K,rfl⟩))

#print axioms Unified.fixed_readings
#print axioms FixedReadings.corollary
end Helmholtz.Main
end
