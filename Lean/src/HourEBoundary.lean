import HourEJacobi
import CoWKBBoundary

/-! Boundary part of the same outgoing parametrix used in the interior.
The common free kernel includes the patch at short chords. All estimates
below use the actual observation with its sqrt(k) factor. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.ContinuousBand Helmholtz.Simple.OpticalComparison
open Helmholtz.Paper.SmoothRows Helmholtz.Paper.WKB
open Helmholtz.Concentration.P1S5Geometry (arcDistance arc_continuous)
open Helmholtz.P1S5Flow.Perturb (rayAmplitudeE chordLengthE)
open MeasureTheory Filter Set Metric
open scoped Real
set_option maxHeartbeats 2100000

variable {s : Survey} {v : VolumeSettings s} {o : Observation} {n : Medium} {k : ℝ}
  {common : Signal} {patch : ℝ → Plane → ℂ}

theorem timesE_eq (s : Survey) (n : Medium) (z : Pair) :
    times s n z.1 z.2 = arcDistance s.b n z := rfl

theorem separatedE_eq (s : Survey) (o : Observation) (z : Pair) :
    z ∈ separated s.b o.ρ ↔ o.ρ ≤ chordLengthE s.b z := by
  change (o.ρ ≤ dist (boundaryPoint s.b z.1) (boundaryPoint s.b z.2)) ↔ _
  rw [dist_comm,dist_eq_norm] <;> rfl

namespace BoundarySettingsE

/-- Values of the patch before subtracting its outgoing correction.
The cutoff and the source term on short chords are shared by all n. -/
def At {s : Survey} (v : VolumeSettings s) (o : Observation) (n : Medium)
    (k : ℝ) (common : Signal) (patch : ℝ → Plane → ℂ) : Prop :=
  (∀ z ∈ separated s.b o.ρ, common z.1 z.2 = 0) ∧
  Measurable (Function.uncurry (nearObservation o.green n s.b k - common)) ∧
  ∃ a b c : Phase, Measurable (Function.uncurry a) ∧ Measurable (Function.uncurry b) ∧
    (∀ z ∈ separated s.b o.ρ, o.c ≤ a z.1 z.2 ∧
      rayAmplitudeE n (times s n z.1 z.2) (a z.1 z.2)) ∧
    (∀ z ∉ separated s.b o.ρ, a z.1 z.2 = 0) ∧
    ∀ z : Pair, |b z.1 z.2| ≤ o.B ∧ |c z.1 z.2-b z.1 z.2| ≤ v.D*(Real.sqrt k)⁻¹ ∧
      patch z.2 (boundaryPoint s.b z.1) = common z.1 z.2 +
        wkb k (times s n z.1 z.2) (a z.1 z.2) (c z.1 z.2)

def Correction {s : Survey} (v : VolumeSettings s) (o : Observation) (n : Medium)
    (k : ℝ) (patch : ℝ → Plane → ℂ) : Prop :=
  ∀ t, Continuous (patch t - pointField s o n k t) ∧
    scaledH2 v.l (1/k) (patch t - pointField s o n k t) (v.A/(k*Real.sqrt k))

def Expansion {s : Survey} (v : VolumeSettings s) (o : Observation) (n : Medium)
    (k : ℝ) (common : Signal) : Prop :=
  (∀ z ∈ separated s.b o.ρ, common z.1 z.2 = 0) ∧
  ∃ (a b : Phase) (R : Signal),
    (∀ z ∈ separated s.b o.ρ, o.c ≤ a z.1 z.2 ∧
      rayAmplitudeE n (times s n z.1 z.2) (a z.1 z.2)) ∧
    (∀ z ∉ separated s.b o.ρ, a z.1 z.2 = 0) ∧
    (∀ z : Pair, |b z.1 z.2| ≤ o.B ∧
      nearObservation o.green n s.b k z.1 z.2 - common z.1 z.2 =
        wkb k (times s n z.1 z.2) (a z.1 z.2) (b z.1 z.2) + R z.1 z.2) ∧
    Integrable (sigSq R) (endpoints (period s.b)) ∧
      (∫ z, sigSq R z ∂endpoints (period s.b)) ≤ (traceCost s.b v.P v.A v.D/k)^2

theorem expansion (hk : 1 ≤ k) (h : At v o n k common patch)
    (hc : Correction v o n k patch) : Expansion v o n k common := by
  obtain ⟨hcommon,hU,a,b,c,ha,hb,hj,hz,hpatch⟩ := h
  let U := nearObservation o.green n s.b k - common
  let u := fun t => patch t - pointField s o n k t
  let R := restored k (times s n) a b U
  have hm : Measurable (Function.uncurry R) := by
    have h₁ : Measurable (fun z : Pair => times s n z.1 z.2) :=
      (arc_continuous (zero_lt_one.trans (s.hd.trans s.hb)) n).measurable
    have h₂ : Measurable (fun z : Pair => a z.1 z.2) := ha
    have h₃ : Measurable (fun z : Pair => b z.1 z.2) := hb
    apply hU.sub
    change Measurable (fun z : Pair => wkb k (times s n z.1 z.2) (a z.1 z.2) (b z.1 z.2))
    unfold wkb Helmholtz.Simple.PhaseLift.wave
    fun_prop
  have hrest : remBound (arcLength s.b) k (traceCost s.b v.P v.A v.D) univ R := by
    refine boundary_remainder (c:=c) (u:=u) hk v.ha v.hd v.disk MeasurableSet.univ
      (Eventually.of_forall hc) hm.aestronglyMeasurable
      (fun z _ => (hpatch z).2.1) ?_
    intro z _
    simp only [U,u,Pi.sub_apply,(hpatch z).2.2,pointField,nearObservation]
    ring
  simp only [remBound,IntegrableOn,Measure.restrict_univ,setIntegral_univ] at hrest
  refine ⟨hcommon,a,b,R,hj,hz,?_,hrest⟩
  intro z
  refine ⟨(hpatch z).1,?_⟩
  change U z.1 z.2 = _ + (U z.1 z.2 - _)
  abel

theorem Expansion.traces (h : Expansion v o n k common) (hk : 1 ≤ k)
    (hC : traceCost s.b v.P v.A v.D ≤ o.C) :
    ∃ (a b : Phase) (R : Signal),
      expansionOn (separated s.b o.ρ) k o.c o.B (times s n) a b
        (nearObservation o.green n s.b k) R ∧
      remBound (period s.b) k o.C (separated s.b o.ρ) R := by
  obtain ⟨h₀,a,b,R,ha,_,he,hi,hr⟩ := h
  refine ⟨a,b,R,?_,hi.integrableOn,?_⟩
  · intro z hz
    refine ⟨(ha z hz).1,(he z).1,?_⟩
    simpa only [h₀ z hz,sub_zero] using (he z).2
  · refine (setIntegral_le_integral hi (Eventually.of_forall fun z => sq_nonneg _)).trans
      (hr.trans (pow_le_pow_left₀ ?_ ?_ 2))
    · unfold traceCost uniformCost
      have hk' := zero_lt_one.trans_le hk
      positivity
    exact div_le_div_of_nonneg_right hC (zero_le_one.trans hk)

theorem traces (hk : 1 ≤ k) (h : At v o n k common patch)
    (hc : Correction v o n k patch) (hC : traceCost s.b v.P v.A v.D ≤ o.C) :
    ∃ (a b : Phase) (R : Signal),
      expansionOn (separated s.b o.ρ) k o.c o.B (times s n) a b
        (nearObservation o.green n s.b k) R ∧
      remBound (period s.b) k o.C (separated s.b o.ρ) R :=
  (expansion hk h hc).traces hk hC

end BoundarySettingsE
end Helmholtz.Simple.Upper
end
