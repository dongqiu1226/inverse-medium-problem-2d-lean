import HourBDefect
import HourBSurvey

/-! Construct both expansions and the pairwise estimates from a family
of approximate fields. The constants in the Sobolev and trace bounds
are chosen after obtaining a uniform physical cut resolvent. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Radial (Profile)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Optimality.AngularParity.Disk.Wide (pointSourcesE all_cuts)
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.ContinuousBand Helmholtz.Simple.OpticalEstimate
open Helmholtz.Simple.OpticalComparison Helmholtz.Paper.WKB
open MeasureTheory Set Filter Metric
open scoped Real
set_option maxHeartbeats 1700000

variable {s : Survey} {o : Observation} {S : Set Medium} {F : Forward}
    {m k₀ M C : ℝ} {H : Profile} {d : Defect.Settings s}

structure Lens (s : Survey) (o : Observation) (S : Set Medium) (m : ℝ) : Prop where
  exponent : m = order o.degree o.β
  family : ∀ n ∈ S, ∃ (U : Rigidity.Traces) (X : Rigidity.Family),
    Rigidity.RayData s.b n.n U X ∧ Rigidity.SantaloFormula s.b n.n X
  short : ∀ n ∈ S, freeShort (boundaryPoint s.b) o.ρ (times s n)
  regularity : ∀ a ∈ S, ∀ b ∈ S, PhaseLift.Regular (timeGap s a b) o.M ∧
    HolderTop (timeGap s a b) (o.degree+1) o.β o.H ∧ ∀ x y, |timeGap s a b x y| ≤ o.W

def Approximation (H : Profile) (s : Survey) (o : Observation) (S : Set Medium)
    (k₀ : ℝ) (d : Defect.Settings s) :=
  ∀ k : ℝ, k₀ ≤ k → pointSourcesE H s o S k ∧ ∃ common : Signal,
    ∀ n ∈ S, ∃ patch : ℝ → Plane → ℂ,
      (∀ t, Defect.At d H o n k t (patch t)) ∧ Defect.InteriorValues d o n k patch ∧
      ∀ v : VolumeSettings s, v.D = d.D → BoundarySettingsE.At v o n k common patch

def Observation.estimated (o : Observation) (s : Survey) (v : VolumeSettings s) (M : ℝ) :=
  {o with C := traceCost s.b v.P v.A v.D, P := M+1}

theorem patches_to_parametrix (c : ClassicalFacts H) (g : Geometry S)
    (hl : Lens s o S m) (hp : Approximation H s o S k₀ d) :
    ∃ (o' : Observation) (v : VolumeSettings s), Parametrix H s o' S m (max 1 k₀) v := by
  obtain ⟨M,C,hM,hC,hcuts⟩ := all_cuts c g
  let v := d.volume hC hM
  let o' := o.estimated s v M
  have h₀ (k : ℝ) (hk : max 1 k₀ ≤ k) (n : Medium) (hn : n ∈ S) :
      ∃ (common : Signal) (patch : ℝ → Plane → ℂ),
        BoundarySettingsE.At v o' n k common patch ∧
        BoundarySettingsE.Correction v o' n k patch ∧ v.At o' n k := by
    obtain ⟨hs,common,hp'⟩ := hp k (le_of_max_le_right hk)
    obtain ⟨patch,ha,hb,he⟩ := hp' n hn
    obtain ⟨hm,_,hr⟩ := hcuts n hn
    obtain ⟨R,hR⟩ := hr k (le_of_max_le_left hk)
    have hu := Defect.correction c (le_of_max_le_left hk) hC hM hR hm.2.1 hs hn ha
    exact ⟨common,patch,he v rfl,hu,Defect.interior_values hC hM hb hu⟩
  refine ⟨o',v,hl.exponent,hl.family,?_,hl.short,hl.regularity,?_,?_,?_⟩
  · intro n hn x _
    have h := (hcuts n hn).1.2.1 x
    change n.n x ≤ M+1
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans h)
  · intro n hn k hk
    obtain ⟨_,_,ha,hb,_⟩ := h₀ k hk n hn
    exact BoundarySettingsE.traces (le_of_max_le_left hk) ha hb le_rfl
  · exact fun k hk => (hp k (le_of_max_le_right hk)).1
  intro n hn k hk
  obtain ⟨_,_,_,_,h⟩ := h₀ k hk n hn
  exact h

def RayAnalysis (s : Survey) (S : Set Medium) (m : ℝ) :=
  ∃ A : ℝ, 0 < A ∧ ∀ a ∈ S, ∃ p : RayMaps s A, p.Estimates ∧ ∀ b ∈ S, p.OnPair a b m

def OpticalConstruction (H : Profile) (S : Set Medium) (m : ℝ) :=
  ∃ (s : Survey) (o : Observation) (k₀ : ℝ) (d : Defect.Settings s),
    s.Valid S ∧ Lens s o S m ∧ Approximation H s o S k₀ d ∧ RayAnalysis s S m

theorem optical_fixed (c : ClassicalFacts H) (g : Geometry S)
    (h : OpticalConstruction H S m) : FixedOptics H S m := by
  obtain ⟨s,o,k₀,d,hv,hl,hp,A,hA,hr⟩ := h
  obtain ⟨o',v,h'⟩ := patches_to_parametrix c g hl hp
  exact ⟨s,o',max 1 k₀,A,v,hA,hv,h',hr⟩

theorem optical_survey (c : ClassicalFacts H) (hJ : BesselNormalization H)
    (g : Geometry S) (hf : ForwardProblem S F) (h : OpticalConstruction H S m) :
    Diff.SurveyData S F m :=
  survey_of_fixed c hJ g hf (optical_fixed c g h)

#print axioms optical_survey
end Helmholtz.Simple.Upper
end
