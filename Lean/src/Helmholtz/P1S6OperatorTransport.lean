import Helmholtz.P1S6Perturbed
import Helmholtz.P1S6QuantizedRow

/-! Lemma 6.3, lines 2513–2555. Class C. Quantized transport, exact equality and h^r N^L remainder. This algebraic bridge applies to the full and cutoff calculi separately. It does not deduce a cutoff estimate from an uncut one. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open Complex

variable (e : OrthonormalBasis (Fin 2) ℝ E) (A : Op E F) (P D : CompOp E F)

def signal (x : Regime) : F := A x.h (fun y => (M.Q x.N y.1 : ℂ))
def incomingSum (r : ℕ) (x : Regime) : F :=
  ∑ i ∈ Finset.range r, (x.h:ℂ)^i • M.incomingOp lee e A i x
def fluxSum (r : ℕ) (x : Regime) : F :=
  ∑ i ∈ Finset.range r, (x.h:ℂ)^i • M.flux lee e P D i x

omit [IsScalarTower ℝ ℂ F] in
theorem transport_operator {r : ℕ} (hr : 0 < r)
    (x : Regime) (adm : M.Admissible x.N x.b) :
    M.signal A x = M.fluxSum lee e P D r x + M.incomingSum lee e A r x +
      M.remainder lee e A P D r x := by
  have he : (fun y : E × E => (M.Q x.N y.1 : ℂ)) =
      ∑ i ∈ Finset.range r, (x.h:ℂ)^i • M.taylorRow lee e i (r-i) x := by
    funext y
    rw [← M.truncated_exact lee e x.hn adm hr x.h y,Finset.sum_apply]
    rfl
  rw [signal,he,map_sum]
  simp only [fluxSum,incomingSum,remainder,map_smul,M.row_exact lee e A P D,smul_sub,smul_add,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  abel

theorem uniform_operator (bg : M.Background)
    (hl : LeftEstimate e A P) (hd : RightEstimate e A D) {r : ℕ} (hr : 0 < r) :
    ∃ B H C : ℝ, 1 ≤ B ∧ 0 < H ∧ 0 < C ∧ ∃ L : ℕ, ∀ x : Regime, B ≤ x.N → x.h ≤ H →
    M.signal A x = M.fluxSum lee e P D r x + M.incomingSum lee e A r x +
      M.remainder lee e A P D r x ∧
    ‖M.remainder lee e A P D r x‖ ≤ C*x.h^r*x.N^L := by
  obtain ⟨B,hB,h⟩ := M.admissible bg
  obtain ⟨H,C,hH,hC,L,u⟩ := M.remainder_rate lee e A P D hl hd r
  refine ⟨B,H,C,hB,hH,hC,L,fun x hn ht => ⟨M.transport_operator lee e A P D hr x ?_, u x ht⟩⟩
  have hg := x.hb
  exact h _ hn x.b (by linarith [abs_nonneg x.b])


#print axioms signal
#print axioms incomingSum
#print axioms fluxSum
#print axioms transport_operator
#print axioms uniform_operator
end Model
end Helmholtz.Instability.P1Flow

