import WFC0Window
import WFC0Assemble

/- Joint consequences of the same disk analysis. The local window and
   the uniform band estimate remain project obligations. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data Strip
open Helmholtz.Critical Helmholtz.Critical.WFC0
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem critical_and_fixed
    {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    {F : ℝ → DiskOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ}
    {A : Op ℂ (Act (Waves area))} {P D : CompOp ℂ (Act (Waves area))}
    {ε : ℝ} {T : Forward} (he : 0 < ε)
    (ai : AnalyticInputs F B e A P D)
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T)
    (localData : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {p : ℕ} (h : LensData (q^2) p),
      ∃ (W : Op ℂ LocalOp) (s : Bool → Slice ℂ), WFC1.LocalWindow h F W s)
    (block : ∀ S : Set Medium, actual.free ∈ S → (∀ n ∈ S, small actual ε n ∧ rays actual 5 n) →
      IsCompact (actual.contrast '' S) → ∃ a b C N₀ : ℝ, 0 < a ∧ a < b ∧ 0 < C ∧
        ∀ x : Pair ε, x.val.1 ∈ S → x.val.2 ∈ S →
          ∀ N ≥ N₀, HalfBand x.val.1 x.val.2 N → blockAt T a b C x N) :
    Conclusion ε T ∧ ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
  have hw : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {p : ℕ} (h : LensData (q^2) p),
      Windows h T ε q := by
    intro q hq p h
    exact actual_windows basis lee ai hT q hq h (localData q hq h)
  exact ⟨assemble_critical T he hw block,
    fun _ _ hp ht => assemble_fixed T he hp ht hw⟩

end Helmholtz.Instability.P1HS.Cone
end
