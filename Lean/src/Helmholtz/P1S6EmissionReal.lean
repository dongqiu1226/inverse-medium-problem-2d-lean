import Helmholtz.P1S6EmissionUniform
import Helmholtz.P1S6CutTransfer

/-! Lemma 6.3, lines 2513–2555. Class C. The whole incoming row is a single real symbol. Its support is incoming for every sufficiently large N, and the diagonal rescaling is valid even for a fixed N. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open Complex

open Emission

variable (e : OrthonormalBasis (Fin 2) ℝ E)

def incomingReal (r : ℕ) (x : Regime) : Slice E :=
  ∑ j ∈ Finset.range r, x.h^j • (M.R lee e j x.N ∘ pin x.b)

theorem incoming_real (A : Op E F) (r : ℕ) (x : Regime) :
    M.incomingAt lee e A r x x.b = realOp A x.h (M.incomingReal lee e r x) := by
  unfold incomingAt incomingReal
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← Complex.ofReal_pow]
  exact algebraMap_smul ℂ (x.h^i) _

theorem incoming_active (r : ℕ) (x : Regime) (ha : M.Admissible x.N x.b) :
    Active (M.incomingReal lee e r x) := by
  intro p hp
  unfold incomingReal at hp
  rw [Finset.sum_apply] at hp
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have hr : M.R lee e i x.N (pin x.b p) ≠ 0 := by
    intro h
    apply hi
    simp [h]
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := M.R_support lee e ha i hr
  exact ⟨h₁,h₂,h₃.le,h₄⟩

theorem incoming_normalized (r : ℕ) (x : ℕ → Regime) (hx : ∀ i, (x i).h ≤ 1) :
    Uniform (fun i => ((x i).N^i)⁻¹ • M.incomingReal lee e r (x i)) := by
  let f (j i : ℕ) := (x i).h^j • (((x i).N^i)⁻¹ • (M.R lee e j (x i).N ∘ pin (x i).b))
  have hb (j : ℕ) : Uniform (f j) := by
    have h : Uniform (fun i => ((x i).N^i)⁻¹ • (M.R lee e j (x i).N ∘ pin (x i).b)) :=
      normalize_symbol (w:=fun _ => 1) (Weighted.trivial_iff.mpr (M.R_bound lee e j)) 0
        (fun i => (x i).hn) (fun i => (x i).hb)
    exact BoundedJets.scale h (c:=fun i => (x i).h^j) (D:=1) (fun i => by
      rw [Real.norm_of_nonneg (pow_pos (x i).hp j).le]
      exact pow_le_one₀ (x i).hp.le (hx i))
  have he (i : ℕ) : ((x i).N^i)⁻¹ • M.incomingReal lee e r (x i) =
      fun y => ∑ j ∈ Finset.range r, f j i y := by
    rw [incomingReal,Finset.smul_sum]
    funext y
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun j _ => congrFun (smul_comm _ _ _) y)
  simp_rw [he]
  exact bounded_sum _ hb

#print axioms incomingReal
#print axioms incoming_real
#print axioms incoming_active
#print axioms incoming_normalized
end Model
end Helmholtz.Instability.P1Flow

