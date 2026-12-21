import HourBGreen
import HourSurvey

/-! Separate the frequency-free ray analysis and the construction
of optical parametrices from the scattering estimates. In particular
the hypotheses below involve neither a far-field map nor estimates of
the data mismatch. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Radial (Profile)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Optimality.AngularParity.Disk.Wide (pointSourcesE)
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.ContinuousBand Helmholtz.Simple.OpticalEstimate
open Helmholtz.Simple.OpticalComparison
open MeasureTheory Set Filter Metric
open scoped Real
set_option maxHeartbeats 1300000

variable {s : Survey} {o : Observation} {a b : Medium} {S : Set Medium} {F : Forward}
  {m k₀ A B D E : ℝ} {H : Profile}

def MultiplierProbe.enlarge (p : MultiplierProbe D A) (h : A ≤ B) : MultiplierProbe D B :=
  ⟨p.K,p.W,p.cont,p.weight,p.supp,
    fun R hr z => (p.decay R hr z).trans
      (mul_le_mul_of_nonneg_right h (by have := zero_lt_one.trans_le hr; unfold kernelEnvelope; positivity)),
    fun z => (p.bound z).trans h⟩

def RayMaps.enlarge (p : RayMaps s A) (h : A ≤ B) : RayMaps s B :=
  ⟨p.read,p.project,p.eval,p.kernel.enlarge h⟩

theorem increase_price {x y : ℝ} (ha : 0 < A) (h : A ≤ B)
    (hx : 0 ≤ x) (hy : x ≤ A*y) : x ≤ B*y := by
  have hp : 0 ≤ y := nonneg_of_mul_nonneg_right (hx.trans hy) ha
  exact hy.trans (mul_le_mul_of_nonneg_right h hp)

theorem RayMaps.Estimates.enlarge {p : RayMaps s A} (hp : p.Estimates)
    (ha : 0 < A) (h : A ≤ B) : (p.enlarge h).Estimates :=
  ⟨fun w hw => increase_price ha h (norm_nonneg _) (hp.incoming w hw),
   fun R hr w hw => increase_price ha h (norm_nonneg _) (hp.low₂ R hr w hw),
   fun R hr x w hw => increase_price ha h (norm_nonneg _) (hp.lowMax R hr x w hw),
   fun R hr w hw ht => increase_price ha h (norm_nonneg _) (hp.middle R hr w hw ht),
   fun R hr x w hw ht => increase_price ha h (norm_nonneg _) (hp.gradient R hr x w hw ht),
   fun R hr x w hw ht => increase_price ha h (norm_nonneg _) (hp.highMax R hr x w hw ht)⟩

theorem RayMaps.OnPair.enlarge {p : RayMaps s A} (hp : p.OnPair a b m)
    (ha : 0 < A) (h : A ≤ B) : (p.enlarge h).OnPair a b m := by
  obtain ⟨g,hg,ht,he,hs⟩ := hp.variation
  exact ⟨⟨g,hg,ht,he,increase_price ha h (Real.sqrt_nonneg _) hs⟩,hp.kernel_eq,
    fun R hr => increase_price ha h (norm_nonneg _) (hp.inverse₂ R hr),
    fun R hr M hm hf => increase_price ha h (norm_nonneg _) (hp.inverseMax R hr M hm hf)⟩

def Observation.adapt (o : Observation) (hd : 0 < D) (he : 0 < E) : Observation :=
  {o with U := D,V := E,hU := hd.le,hV := he.le}

/-- Geodesic data and asymptotics of actual solutions on a single
circle. The lower bound on the leading amplitude is needed on the
separated set only. -/
structure Parametrix (H : Profile) (s : Survey) (o : Observation) (S : Set Medium)
    (m k₀ : ℝ) (v : VolumeSettings s) : Prop where
  exponent : m = order o.degree o.β
  family : ∀ n ∈ S, ∃ (U : Rigidity.Traces) (X : Rigidity.Family),
    Rigidity.RayData s.b n.n U X ∧ Rigidity.SantaloFormula s.b n.n X
  ceiling : ∀ n ∈ S, ∀ x ∈ closedBall (0:Plane) s.b, n.n x ≤ o.P
  short : ∀ n ∈ S, freeShort (boundaryPoint s.b) o.ρ (times s n)
  regularity : ∀ a ∈ S, ∀ b ∈ S, PhaseLift.Regular (timeGap s a b) o.M ∧
    HolderTop (timeGap s a b) (o.degree+1) o.β o.H ∧ ∀ x y, |timeGap s a b x y| ≤ o.W
  traces : ∀ n ∈ S, ∀ k : ℝ, k₀ ≤ k →
    ∃ (A r : Phase) (R : Signal),
      expansionOn (separated s.b o.ρ) k o.c o.B (times s n) A r
        (nearObservation o.green n s.b k) R ∧
      remBound (period s.b) k o.C (separated s.b o.ρ) R
  sources : ∀ k : ℝ, k₀ ≤ k → pointSourcesE H s o S k
  bulk : ∀ n ∈ S, ∀ k : ℝ, k₀ ≤ k → v.At o n k

def FixedOptics (H : Profile) (S : Set Medium) (m : ℝ) :=
  ∃ (s : Survey) (o : Observation) (k₀ A : ℝ) (v : VolumeSettings s), 0 < A ∧
    s.Valid S ∧ Parametrix H s o S m k₀ v ∧
    ∀ a ∈ S, ∃ p : RayMaps s A, p.Estimates ∧ ∀ b ∈ S, p.OnPair a b m

theorem survey_of_fixed (c : ClassicalFacts H) (hJ : BesselNormalization H)
    (g : Geometry S) (hf : ForwardProblem S F) (h : FixedOptics H S m) :
    Diff.SurveyData S F m := by
  obtain ⟨s,o,k₀,B,v,hB,hv,hp,hr⟩ := h
  obtain ⟨D,E,L,hD,hE,hu⟩ := physical_green c hJ g hf hv v
  intro A₀ h₀
  let A := max A₀ (max B L)
  have hA : A₀ ≤ A := le_max_left _ _
  have hB' : B ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL : L ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨s,o.adapt hD hE,max 1 k₀,A,hA,hv,?_,?_⟩
  · refine ⟨hp.exponent,hp.family,hp.ceiling,hp.short,hp.regularity,
      fun n hn k hk => hp.traces n hn k (le_of_max_le_right hk),?_⟩
    intro a ha b hb k hk
    exact (hu o k (le_of_max_le_left hk) (hp.sources k (le_of_max_le_right hk)) a ha b hb).1
  intro a ha
  obtain ⟨p,he,hw⟩ := hr a ha
  refine ⟨p.enlarge hB',he.enlarge hB hB',?_⟩
  intro b hb
  refine ⟨(hw b hb).enlarge hB hB',?_⟩
  intro k hk hk'
  have hk₀ := le_of_max_le_right hk'
  exact (hu (o.adapt hD hE) k hk (hp.sources k hk₀) a ha b hb).2 (hp.bulk a ha k hk₀)
    (hp.bulk b hb k hk₀) A hL

#print axioms survey_of_fixed
end Helmholtz.Simple.Upper
end
