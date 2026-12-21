import UnifiedLens
import FinishConsequences

/-! Class C, main.tex 139–165, 193–347, 671–741 and 2506–2508.
The analytic continuation, simple-metric and instability arguments use
one measured error on every positive window, with no hypothesis that a
pointwise density, homogeneity law or operator realization is supplied. -/
noncomputable section
namespace Helmholtz.Main
open Set MeasureTheory
open scoped ContDiff Real
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Simple.Diff.Regularization (differentiableMedia)
open Helmholtz.Instability.P1HS
open Helmholtz.Instability.P1HS.Cone.Manuscript (hsSize LensResults)
open Helmholtz.Direct.Comparison (PhysicalMap deltaE)
open Helmholtz.Critical (gap err)
open Helmholtz.Critical.WFC0 (Pair)
open Angular
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 2400000

/-- The choice of a pointwise plane-wave representation is shared by
all materials and all windows. The third component concerns the exact
normalization of the mean used for the simple-metric stability bounds. -/
def PlaneReadings (F : Forward) :=
  ∃ W : Direct.Acoustic.Forward, PhysicalMap (media differentiableMedia) W ∧
    Labels differentiableMedia F W ∧
    ∀ m n : Angular.Material,
      (∀ k : ℝ, 0 < k → mismatch F m.val n.val k =
        Direct.Acoustic.error W m.val.n n.val.n k) ∧
      ∀ R : ℝ, 0 < R → Data.mean (mismatch F m.val n.val) R =
        deltaE W m.val.n n.val.n (1/2) R

theorem Paper.plane_readings {F : Forward} (p : Paper F) : PlaneReadings F := by
  obtain ⟨W,hW,hw⟩ := choose_data p.physical
  refine ⟨W,hW,hw,?_⟩
  intro m n
  refine ⟨fun k hk => hw.error m.property n.property hk,?_⟩
  intro R hR
  rw [← upper_half]
  exact mean_error hw m.property n.property (by norm_num) hR

def OperatorReadings (F : Forward) (K : KernelFamily) :=
  ∀ m n : Angular.Material, ∀ k : Angular.Frequency,
    ∀ {ι : Type} (b : HilbertBasis ι ℂ (Waves arc)),
      let Δ := scatteringMatrix K m k - scatteringMatrix K n k
      HasSum (fun j => ‖Δ (b j)‖^2) ((hsSize b Δ)^2) ∧
      mismatch F m.val n.val k.val = ‖alpha k.val‖ * hsSize b Δ

/-- §6 twins have the same physical contrast and measured error as §§2–5. -/
theorem pair_readings {ε : ℝ} (x : Pair ε) (F : Forward) :
    gap x = energyError x.val.1 x.val.2 ∧
    err F x = mismatch F x.val.1 x.val.2 ∧
    err F x = observedError F F x.val.1 x.val.2 := ⟨rfl,rfl,rfl⟩

structure Unified (F : Forward) (K : KernelFamily) : Prop where
  sectionOne : SectionOne F
  physical : Reads F K
  plane : PlaneReadings F
  measured : OperatorReadings F K
  lenses : LensResults K
  unique : ∀ G : Forward, ∀ L : KernelFamily, Acoustic.ForwardProblem differentiableMedia G →
    Reads G L → ∀ m k, scatteringMatrix K m k = scatteringMatrix L m k

theorem assemble {F : Forward} {K : KernelFamily} (h : SectionOne F)
    (hk : Reads F K) (hl : LensResults K) : Unified F K := by
  refine ⟨h,hk,h.results.plane_readings,?_,hl,?_⟩
  · intro m n k ι b
    exact Reads.hs_error b hk m n k
  intro G L g hl' m k
  exact hk.independent h.results hl' g m k

/-- Independent readings on arbitrary positive windows. This also handles
singleton windows and subsets with no assumption that a maximum is attained. -/
theorem Unified.window {F : Forward} {K : KernelFamily} (u : Unified F K)
    {S T : Set Medium} {G H : Forward} (g : Acoustic.ForwardProblem S G)
    (h : Acoustic.ForwardProblem T H) (m n : Angular.Material)
    (hm : m.val ∈ S) (hn : n.val ∈ T) {I : Set ℝ} (hi : I ⊆ Ioi 0)
    {ι : Type} (b : HilbertBasis ι ℂ (Waves arc)) :
    maximum (observedError G H m.val n.val) I =
      sSup {x : ℝ | ∃ k : Angular.Frequency, k.val ∈ I ∧
        ‖alpha k.val‖ * hsSize b (scatteringMatrix K m k - scatteringMatrix K n k) = x} := by
  have eq (k : Angular.Frequency) :
      observedError G H m.val n.val k.val =
        ‖alpha k.val‖ * hsSize b (scatteringMatrix K m k - scatteringMatrix K n k) :=
    (u.sectionOne.results.compare_readings m.property n.property g hm h hn k.property).symm.trans
      (u.measured m n k b).2
  unfold maximum
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨⟨k,hi hk⟩,hk,(eq ⟨k,hi hk⟩).symm⟩
  rintro ⟨k,hk,rfl⟩
  exact ⟨k.val,hk,eq k⟩

#print axioms Unified.window
#print axioms Paper.plane_readings
#print axioms pair_readings
#print axioms assemble
end Helmholtz.Main
end
