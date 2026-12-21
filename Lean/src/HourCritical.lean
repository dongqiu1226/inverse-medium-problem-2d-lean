import HourRowEntry

noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data Strip
open Helmholtz.Critical Helmholtz.Critical.WFC0 Helmholtz.HourD
open Helmholtz.Nontrapping.ShellGain
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem critical_blocks {H : Radial.Profile} {ε : ℝ} {T : Forward} (he : 0 < ε)
    (o : OpticalFacts) (c : ClassicalFacts H)
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T)
    (rows : RowInputs {n | small actual ε n} T) :
    Nonempty (Helmholtz.Main.RadialBlocks {n | small actual ε n} T) := by
  let S := {n | small actual ε n}
  have hb : ∀ u ∈ S, ∀ x, 1/2 ≤ u.n x ∧ u.n x ≤ 1 :=
    fun u hu x => ⟨(hu.2.2.1 x).1.le,(hu.2.2.1 x).2.1⟩
  have hesc : Escapes S := radial_escape (fun _ hu x => (hu.2.2.1 x).2.2)
  have hg := geometry_h52 o (by norm_num : (0:ℝ)<1/2) hb he.le
    (fun _ hu => Band.critical_prior hu) hesc
  exact from_rows c hg hT (s := 5/2) (P := 2*ε) (by norm_num) (by positivity)
    (fun _ hu _ hv => Nontrapping.PhysicalPrior.prior_pair
      (Band.critical_prior hu) (Band.critical_prior hv)) rows

def restrict_blocks {S S' : Set Medium} {T : Forward}
    (z : Helmholtz.Main.RadialBlocks S T) (h : S' ⊆ S) :
    Helmholtz.Main.RadialBlocks S' T where
  ℓ := z.ℓ
  op := z.op
  a := z.a
  b := z.b
  h₀ := z.h₀
  C := z.C
  C₁ := z.C₁
  ha := z.ha
  hab := z.hab
  hh := z.hh
  hC := z.hC
  hc := z.hc
  one := z.one
  multiplier := fun _ hu _ hv => z.multiplier _ (h hu) _ (h hv)
  integral := fun _ hu _ hv => z.integral _ (h hu) _ (h hv)
  estimate := fun _ hu _ hv => z.estimate _ (h hu) _ (h hv)

theorem critical_from_rows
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
    {H : Radial.Profile} (c : ClassicalFacts H) (o : OpticalFacts)
    (ex : Source.ExteriorExpansion) (hs : Source.SameHankel B H)
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (charts : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {p : ℕ} (h : LensData (q^2) p),
      ∃ (W : Op ℂ LocalOp) (s : Bool → Slice ℂ) (U : WFC1.SphereChart E),
        WFC1.LocalInputs h F W s U lee)
    (rows : RowInputs {n | small actual ε n} T) :
    Conclusion ε T ∧ ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
  obtain ⟨z⟩ := critical_blocks he o c hT rows
  refine instability_from_modes (E:=E) basis lee he w hw pairing rules hB hj hu hf
    (fun _ hk => Source.law c ex hs (zero_lt_one.trans_le hk) (hf _ hk).1) hT charts
    (Band.critical_continuous c hT) ?_
  intro S _ hS _
  exact ⟨restrict_blocks z (fun _ h => (hS _ h).1)⟩

end Helmholtz.Instability.P1HS.Cone
end
