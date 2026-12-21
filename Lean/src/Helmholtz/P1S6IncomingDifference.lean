import Helmholtz.P1S6PulledRate
import Helmholtz.P1S6OperatorTransport

/-! Lemma 6.3, lines 2513–2555. Class C. The m-th finite difference of the entire incoming family has polynomial size. Only a zeroth-order L² bound for a bounded sequence is used. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open Complex

open Difference

def complexSlice : Slice E →ₗ[ℝ] CSlice E where
  toFun := toComplex
  map_add' a d := by funext x;simp [toComplex]
  map_smul' c a := by funext x;simp [toComplex,Complex.real_smul]

variable (e : OrthonormalBasis (Fin 2) ℝ E) (A : Op E F)

def realOp (h : ℝ) : Slice E →ₗ[ℝ] F :=
  ((A h).restrictScalars ℝ).comp complexSlice

def ZeroEstimate := LinearSequence (fun _ => 1) (fun h a => realOp A h a)

def incomingAt (r : ℕ) (x : Regime) (b : ℝ) : F :=
  ∑ i ∈ Finset.range r, (x.h:ℂ)^i • realOp A x.h (M.R lee e i x.N ∘ pin b)

theorem incomingAt_eq (r : ℕ) (x : Regime) :
    M.incomingAt lee e A r x x.b = M.incomingSum lee e A r x := rfl

variable {f : Regime → F}

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem rate_shift (hf : Rate 0 f) (m : ℕ) :
    Rate 0 (fun x => (x.h:ℂ)^m • f x) := by
  obtain ⟨B,C,hB,hC,L,h⟩ := hf
  refine ⟨min B 1,C,lt_min hB zero_lt_one,hC,L,fun x hx => ?_⟩
  obtain ⟨hb,hh⟩ := le_min_iff.mp hx
  rw [norm_smul,norm_pow,norm_real,Real.norm_of_nonneg x.hp.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ x.hp.le hh)).trans (h x hb)

theorem step_scalar (z : ℂ) (t b : ℝ) (m : ℕ) (f : ℝ → F) :
    step t m (fun s => z • f s) b = z • step t m f b := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    simp only [step,ih,← smul_sub]
    exact smul_comm _ _ _

theorem incoming_rate (ha : ZeroEstimate A) (r m : ℕ) :
    Rate 0 (fun x => step (increment m x) m (M.incomingAt lee e A r x) x.b) := by
  have he (x : Regime) :
      step (increment m x) m (M.incomingAt lee e A r x) x.b =
      ∑ i ∈ Finset.range r, (x.h:ℂ)^i • step (increment m x) m
        (fun s => realOp A x.h (M.R lee e i x.N ∘ pin s)) x.b := by
    refine (step_sum (Finset.range r) (increment m x) x.b m
      (fun i s => (x.h:ℂ)^i • realOp A x.h (M.R lee e i x.N ∘ pin s))).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    exact step_scalar _ _ _ _ (fun s => realOp A x.h (M.R lee e i x.N ∘ pin s))
  simp_rw [he]
  exact Rate.sum (Finset.range r)
    (fun i x => (x.h:ℂ)^i • step (increment m x) m
      (fun s => realOp A x.h (M.R lee e i x.N ∘ pin s)) x.b)
    (fun i _ => rate_shift (difference_rate (M.R_bound lee e i) m (realOp A) ha) i)


#print axioms complexSlice
#print axioms realOp
#print axioms ZeroEstimate
#print axioms incomingAt
#print axioms incomingAt_eq
#print axioms rate_shift
#print axioms step_scalar
#print axioms incoming_rate
end Model
end Helmholtz.Instability.P1Flow

