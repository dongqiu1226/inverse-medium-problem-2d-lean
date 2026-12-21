import NextC
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)


open Helmholtz.Instability.Patch.WFC1
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {r p : ℕ} (h : LensData r p) (F : ℝ → DiskOp)
    (A : Op ℂ LocalOp) (q : Bool → Slice ℂ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def StripRealization (S : SphereChart E) (lee : LeeFlow (Phase ℂ)) : Prop :=
  LocalPrinciple A lee ∧ Localization A ∧ InteriorRegularity ∧ GreenTesting ∧ GradientPlancherel ∧
  (∀ J : ℕ, 3 ≤ J → ∀ rev, StripInputs h F A q J rev) ∧
  (∀ j : ℕ, 3 ≤ j → ∀ a : ℝ, 0 < a →
      ∃ D N₀ : ℝ, 0 < D ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^j), ∀ x y,
      ∀ n : ℕ, (n+1)%2 = 1 → n+1 < 2*r →
      ‖readTerm (diskModel h.model) N k (F k) n x
        (offAxis (diskModel h.model) k (F k) A (q false) (q true) y)‖ ≤ D*N^(-a) ∧
      ∀ rev, DistantPieces h F A q S N k x y n rev (D*N^(-a)))

theorem chart_from_realization (S : SphereChart E) (lee : LeeFlow (Phase ℂ))
    (data : StripRealization h F A q S lee) : ChartControl h F A q S := by
  obtain ⟨hP,hL,h₁,h₂,h₃,hs,ho⟩ := data
  exact control_from_strips h F A q S lee hP hL h₁ h₂ h₃ hs ho
end Helmholtz.Instability.P1HS.Cone.WFC1
end
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data Strip
open Helmholtz.Critical Helmholtz.Critical.WFC0
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem instability_from_strips
    {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    {F : ℝ → DiskOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ}
    {A : Op ℂ (Act (Waves area))} {P D : CompOp ℂ (Act (Waves area))}
    {ε : ℝ} {T : Forward} (he : 0 < ε)
    (w : WeylBounds e A P D)
    (hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A)
    (pairing : UncutPairing A) (rules : ProductRules A P D)
    (hB : Hankel.Outgoing B) (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k))
    (hfree : ∀ k : ℝ, 1 ≤ k → FreeSourceLaw k (F k))
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (charts : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {p : ℕ} (h : LensData (q^2) p),
      ∃ (W : Op ℂ LocalOp) (s : Bool → Slice ℂ) (U : WFC1.SphereChart E),
        WFC1.StripRealization h F W s U lee)
    (hcont : ∀ p, small actual ε p → ContinuousOn (T p) (Ioi 0))
    (radial : ∀ S : Set Medium, actual.free ∈ S →
      (∀ n ∈ S, small actual ε n ∧ rays actual 5 n) →
      IsCompact (actual.contrast '' S) → Nonempty (Helmholtz.Main.RadialBlocks S T)) :
    Conclusion ε T ∧ ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
  refine instability_from_charts (E:=E) basis lee he w hw pairing rules hB hj hu hf hfree hT ?_ hcont radial
  intro q hq p h
  obtain ⟨W,s,U,data⟩ := charts q hq h
  exact ⟨W,s,U,WFC1.chart_from_realization h F W s U lee data⟩
end Helmholtz.Instability.P1HS.Cone
end
