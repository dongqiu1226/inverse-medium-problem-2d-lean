import WFC0Window
import WFC0Assemble
import WFC3Block

/-! Conditional section 6 assembly. Both project obligations are visible
in the types: LocalWindow (6.2) and Band.input (Section 4). The latter
does not enter the corollary. No rate or sample family is an input. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data Strip
open Helmholtz.Critical.WFC0
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    {F : ℝ → DiskOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ}
    {A : Op ℂ (Act (Waves area))} {P D : CompOp ℂ (Act (Waves area))}
    {ε : ℝ} {T : Forward}

include basis lee

theorem theorem_1_3_conditional (he : 0 < ε) (ai : AnalyticInputs F B e A P D)
    (hT : Acoustic.ForwardProblem {n | Helmholtz.Critical.small actual ε n} T)
    (localData : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {p : ℕ} (h : LensData (q^2) p),
      ∃ (W : Op ℂ LocalOp) (s : Bool → Slice ℂ), WFC1.LocalWindow h F W s)
    (hcont : ∀ p, Helmholtz.Critical.small actual ε p →
      ∀ m, Helmholtz.Critical.small actual ε m → ContinuousOn (mismatch T p m) (Ioi 0))
    (hblock : ∀ S : Set Medium, actual.free ∈ S →
      (∀ n ∈ S, Helmholtz.Critical.small actual ε n ∧ Helmholtz.Critical.rays actual 5 n) →
      IsCompact (actual.contrast '' S) → Band.input S T) :
    Conclusion ε T := by
  refine assemble_critical T he (fun q hq _ h =>
    actual_windows basis lee ai hT q hq h (localData q hq h)) ?_
  intro S hf hs hc
  exact Band.block_on_family (M:=actual) (ε:=ε) (T:=5)
    (fun p hp m hm => hcont p (hs p hp).1 m (hs m hm).1) (hblock S hf hs hc)

theorem corollary_1_1_conditional (he : 0 < ε) {p θ : ℝ} (hp : 0 < p) (ht : 0 < θ)
    (ai : AnalyticInputs F B e A P D)
    (hT : Acoustic.ForwardProblem {n | Helmholtz.Critical.small actual ε n} T)
    (localData : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {j : ℕ} (h : LensData (q^2) j),
      ∃ (W : Op ℂ LocalOp) (s : Bool → Slice ℂ), WFC1.LocalWindow h F W s) :
    Corollary ε p θ T :=
  assemble_fixed T he hp ht (fun q hq _ h =>
    actual_windows basis lee ai hT q hq h (localData q hq h))

#print axioms theorem_1_3_conditional
#print axioms corollary_1_1_conditional
end Helmholtz.Instability.P1HS.Cone
end
