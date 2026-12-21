import Helmholtz.P1S6Word
import Helmholtz.P1S6Index

/-! Lemma 6.3, lines 2513–2555. Class C. Real differential coefficients beyond the leading Hamilton bracket. The ordered words supply the correct multinomial weights. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : Fin 2 → E)

def coordinateWord {n : ℕ} (v : Fin n → Fin 2) :=
  List.ofFn fun i => (e (v i), (0:E), (0:ℝ))

def frequencyWord {n : ℕ} (v : Fin n → Fin 2) :=
  List.ofFn fun i => ((0:E), e (v i), (0:ℝ))

def weight (j : ℕ) : ℝ :=
  if j % 2 = 0 then (-1:ℝ)^(j/2) / (2^j * (j+1).factorial) else 0

def monomial (j : ℕ) (v : Fin (j+1) → Fin 2) (N : ℝ) (a : Phase E → ℝ) (x : Phase E) :=
  word (coordinateWord e v) (M.index N) x * word (frequencyWord e v) a x

def D (j : ℕ) (N : ℝ) (a : Phase E → ℝ) (x : Phase E) :=
  weight j * ∑ v : Fin (j+1) → Fin 2, M.monomial e j v N a x

omit [FiniteDimensional ℝ E] in
theorem D_bound {a : ℝ → Phase E → ℝ} (ha : Moderate a) (j : ℕ) :
    Moderate (fun N => M.D e j N (a N)) := by
  have hm (v : Fin (j+1) → Fin 2) :
      Moderate (fun N => M.monomial e j v N (a N)) :=
    (M.moderate_index.ordered (coordinateWord e v)).product (ha.ordered (frequencyWord e v))
  have h := Moderate.sum_all (fun v N => M.monomial e j v N (a N)) hm
  exact (Moderate.constant (weight j)).product h

omit [FiniteDimensional ℝ E] in
theorem D_odd (j : ℕ) (hj : j % 2 = 1) (N : ℝ) (a : Phase E → ℝ) (x : Phase E) :
    M.D e j N a x = 0 := by
  simp [D,weight,hj]

#print axioms coordinateWord
#print axioms frequencyWord
#print axioms weight
#print axioms monomial
#print axioms D
#print axioms D_bound
#print axioms D_odd
end Model
end Helmholtz.Instability.P1Flow

