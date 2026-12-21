import Helmholtz.P1S4FixedRow
import Helmholtz.P1S4RawProp
import Helmholtz.P1S4ActualJets

/-! Lemmas 4.2 and 4.7, C. Construct a leg from the two
physical cutoffs and the actual spectral propagator. Its raw
kernel, row estimates and continuity are all consequences. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Profile Helmholtz.P1S4Calculus
open Helmholtz.P1Path Helmholtz.P1S4Mean Helmholtz.P1S4Reference
open Helmholtz.P1S4RawProp
open scoped Real
namespace Helmholtz.P1S4Actual

def physical (m : ℝ → Plane → ℝ) (b c : Symbol) (χ : ℝ → ℝ) :=
  fun h t => P1S4Embed.kernel (operator m χ h t) (fixedRow b h) (fixedRow c h)

def near (b : Symbol) (p : Phase) (d : ℝ) : Prop :=
  ∀ z ∈ tsupport (Function.uncurry b), dist z p ≤ d

variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b c : Symbol} {T d : ℝ}
variable {p q : Phase} {Φ : Flow} {Ψ : ℝ → Flow}

theorem near.localize (hb : near b p d) (h : ℝ) :
    Local (fun _ => lift b) p d h := by
  intro z hz
  apply hb
  have hu : tsupport (lift b) ⊆ tsupport (Function.uncurry b) := by
    apply closure_mono
    intro x hx
    by_contra hn
    apply hx
    change (b x.1 x.2:ℂ) = 0
    exact_mod_cast (show b x.1 x.2 = 0 from not_ne_iff.mp hn)
  exact hu hz

theorem pair_data (m : ℝ → Plane → ℝ) (T : ℝ) (H : Profile χ)
    (hb : Pure b) (hc : Pure c) (hp : near c p d) (hq : near b q d) :
    PairData T d p q (fun _ => lift b) (fun _ => lift c) (fixedOp b) (fixedOp c)
      (operator m χ) (physical m b c χ) := by
  obtain ⟨C,hC,hbound⟩ := norm_bound H.smooth.continuous H.compact
  refine ⟨hb.cutoff,hc.cutoff,Eventually.of_forall hq.localize,Eventually.of_forall hp.localize,
    ⟨C,hC,Eventually.of_forall fun h t _ => hbound _ h t⟩,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh t _
  exact ⟨(P1S4Embed.smooth_kernel (hb.realizes hh) (hc.realizes hh) _).continuous,
    P1S4Embed.actual (hb.realizes hh) (hc.realizes hh) _⟩

def leg (hm : Smoothing m) (hu : LimitUniqueness m)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hΦ : Close Ψ Φ) (H : Profile χ) (hb : Pure b) (hc : Pure c)
    (hp : near c p d) (hq : near b q d)
    (hcharts : P1S4Global.Charts m Ψ (fun _ => lift b) (fun _ => lift c) χ
      (localized (fixedOp b) (fixedOp c) (operator m χ)) T d) :
    Leg T d Φ p q (physical m b c χ) where
  m := m
  Ψ := Ψ
  b := fun _ => lift b
  c := fun _ => lift c
  χ := χ
  B := fixedOp b
  D := fixedOp c
  A := operator m χ
  smooth := hm
  unique := hu
  trajectory := hΨ
  common := hΦ
  pair := pair_data m T H hb hc hp hq
  charts := hcharts

#print axioms near.localize
#print axioms pair_data
#print axioms leg
end Helmholtz.P1S4Actual
end
