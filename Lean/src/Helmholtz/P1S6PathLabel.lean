import Helmholtz.P1S6WrongOrder

/-! Lemma 6.2, lines 2310–2332. Class C. The final source of a path is determined by a single value of all frequency-dependent inputs. This permits arbitrary relabeling, including subsequence selection. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


variable (M : Model ℂ)

def pathAt (F : LocalOp) (N : ℝ) (u : Waves area) (L : List (Model ℂ)) :=
  lastSource M (fun _ => F) (fun _ => N) (fun _ => u) L 0

theorem at_index (F : ℕ → LocalOp) (N : ℕ → ℝ) (u : ℕ → Waves area)
    (L : List (Model ℂ)) (i : ℕ) :
    lastSource M F N u L i = pathAt M (F i) (N i) (u i) L := by
  induction L generalizing u with
  | nil => simp only [pathAt,lastSource]
  | cons P L ih =>
    cases L with
    | nil => simp only [pathAt,lastSource,emit]
    | cons Q L =>
      rw [lastSource,ih]
      unfold pathAt
      conv_rhs => rw [lastSource]
      rfl

#print axioms pathAt
#print axioms at_index
end Cone
end Helmholtz.Instability.P1HS

