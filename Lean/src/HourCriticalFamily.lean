import HourCritical
import HourFundamental
import HourFProjection
import HourCAssembly

/- §6. Both projection branches use precisely the same disk inverse,
the same Weyl operator and one choice of cone width. No data on the
lens are passed into the construction of the free resolvent. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data Strip
open Helmholtz.Critical Helmholtz.Critical.WFC0 Helmholtz.HourD
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Instability.Patch.WFC1
open WFC1 WFC1.RigidStrip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {A : Op ℂ LocalOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def ProjectionSteps (A : Op ℂ LocalOp) (B : ℂ → ℂ) (lee : LeeFlow (Phase ℂ))
    (U : SphereChart E) : Prop :=
  ∀ {F : ℝ → DiskOp}, Optics F A lee B →
  ∀ {r p : ℕ} {h : LensData r p} {δ : ℝ}, Margin h δ →
    WFC1.Elimination h F A (select δ) ∧
    ∀ J : ℕ, 3 ≤ J → ∀ a : ℝ, 0 < a →
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ x y,
      ∀ n : ℕ, n < 2*r → ∀ rev, WFC1.DistantPieces h F A (select δ) U N k x y n rev (N^(-a))

theorem projected_inputs {U : SphereChart E} {F : ℝ → DiskOp}
    (o : Optics F A lee B) (step : ProjectionSteps A B lee U)
    {r p : ℕ} {h : LensData r p} {δ : ℝ} (m : Margin h δ) :
    WFC1.LocalInputs h F A (select δ) U lee := by
  obtain ⟨elim,far⟩ := step o m
  refine ⟨o.principle,o.loc,o.interior,o.green,o.plancherel,
    fun J _ rev => actual_strips o m J rev,elim,?_⟩
  intro J hJ a ha
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 ((far J hJ a ha).and (eventually_ge_atTop 1))
  refine ⟨1,N₀,zero_lt_one,(hN N₀ le_rfl).2,?_⟩
  intro N hn k hk x y n _ hl rev
  rw [one_mul]
  exact (hN N hn).1 k hk x y n (by omega) rev

theorem critical_family
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {ε : ℝ} {T : Forward} (he : 0 < ε)
    (w : WeylBounds e A P D)
    (hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A)
    (pairing : UncutPairing A) (rules : ProductRules A P D)
    (hB : Hankel.Outgoing B) {H : Radial.Profile} (c : ClassicalFacts H) (o : OpticalFacts)
    (hj : BesselNormalization H) (ex : Source.ExteriorExpansion) (hs : Source.SameHankel B H)
    (ck : Source.CompactKernel) (gps : Source.MonotoneSourceEstimate (Source.fill B))
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T)
    (pr : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (g : GreenTesting) (j : GradientPlancherel)
    {U : SphereChart E} (step : ProjectionSteps A (Source.fill B) lee U)
    (rows : RowInputs {n | small actual ε n} T) :
    Conclusion ε T ∧ ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
  obtain ⟨ι,hι,⟨basis⟩⟩ := arc_basis
  letI : Countable ι := hι
  have hb := Source.fill_same hs
  have hf := Source.fundamental c hb
  have hn := Source.normal_fill hs hj
  have hx := Source.outgoing_fill hB
  obtain ⟨F,hF⟩ := Source.family ck c hb gps
  have opt : Optics F A lee (Source.fill B) :=
    ⟨hw,w.sequences.2.2,pr,loc,ps,hx,hn,hf,hF,i,g,j⟩
  refine critical_from_rows (E:=E) basis lee he w hw pairing rules hx hn hf hF c o ex hb hT ?_ rows
  intro q _ p h
  obtain ⟨δ,m⟩ := margin_exists h
  exact ⟨A,select δ,U,projected_inputs opt step m⟩

end Helmholtz.Instability.P1HS.Cone
end
