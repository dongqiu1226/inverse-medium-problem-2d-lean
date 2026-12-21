import FinishCrossAnnulusLiteral
import FinishCrossAnnulusCentre
import FinishAClock

/-!
main.tex, 798 and 1204–1220 (C). The choices in Lemma 4.8 work for
the full annulus and the exact long kernel, at every fixed derivative
order and every real accuracy exponent.  The only additional inputs are
the same interior estimates as for Lemmas 4.2 and 4.3.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.HourD.Flight (compactEscape common_exit ClassAt)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.WaveWindow.Control (Eligible)
variable {S a b T : ℝ} {G : ClassAt} {χ ϑ «ω» : ℝ → ℝ}

/-- main.tex 915–917 and 1204–1209 (C).  Use one plateau past both
escape times and retain its size in the conclusion. -/
theorem shared_plateau (ref : StaticConstruction.ReferenceRules)
    (spec : PositiveSpectralTheorem) (speed : Terminal.FiniteSpeed)
    (hg : compactEscape G) (hs : 3/2 < S) (H : Energy χ a b) (J : Energy ϑ a b) :
    ∃ (T : ℝ) («ω» : ℝ → ℝ), Clock «ω» T ∧ Ready G S T χ «ω» ∧ Ready G S T ϑ «ω» ∧
      ∃ t₀ : ℝ, 2 ≤ t₀ ∧ T = t₀+2 ∧
        (∀ t, |t| ≤ t₀ → «ω» t = 1) ∧ (∀ t, 2*t₀ ≤ |t| → «ω» t = 0) := by
  have rules := StaticConstruction.symbol_rules ref.classical
  have law := Terminal.cosine_law spec speed
  have ha := H.pos
  have hb := ha.trans_le H.order
  have ho : Ioo (a^2) (b^2) ⊆ Icc (a^2) (b^2) := Ioo_subset_Icc_self
  obtain ⟨t,ht,hu⟩ := common_exit hg hs (sq_pos_of_pos ha) (sq_pos_of_pos hb)
    (H.cover.trans ho) H.profile rules law
  obtain ⟨s,hs',hv⟩ := common_exit hg hs (sq_pos_of_pos ha) (sq_pos_of_pos hb)
    (J.cover.trans ho) J.profile rules law
  obtain ⟨«ω»,hω,he,hd⟩ := choose_plateau (show 0 < t+s+2 by linarith)
  refine ⟨t+s+2+2,«ω»,hω,?_,?_,t+s+2,by linarith,rfl,he,?_⟩
  · intro m M d hm
    exact hu _ (by linarith) «ω» (fun u h hn => by linarith [hd u h hn])
      m M.flow d M.smooth M.unique hm M.solves
  · intro m M d hm
    exact hv _ (by linarith) «ω» (fun u h hn => by linarith [hd u h hn])
      m M.flow d M.smooth M.unique hm M.solves
  intro x hx
  exact hω.stop x (by linarith)

#print axioms shared_plateau
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end

noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter LongChain
open scoped Topology ContDiff
open Helmholtz.Data (Medium)
open Helmholtz.HourD.Flight (regularized)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.HourD (Operators CoreOptics ClassicalFacts BesselNormalization Escapes limits)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Concentration.Shortening.Rounding (Positive)
open Helmholtz.Concentration.Virial (C1Close)
open Helmholtz.Main.Evaluation (Homogeneous Interior)
set_option maxHeartbeats 3200000

def PaperLongFamily (S : Set Medium) (G : Set Coeff) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (D : Operators) (c u S₀ : ℝ) :=
  ∀ o : Option ↥G, ∃ (χ «ω» α : ℝ → ℝ) (l : Plane → ℝ) (a b T τ γ₀ C : ℝ) (M N : ℕ)
    (p : Plan S G μ c u 2 τ T (Late.strongRequirement T c u) χ M N),
    Pinned o S p.δ p.z.w p.code ∧
    BandLight χ (c/2) (2*u) ∧ Bright χ (c/2) (2*u) ∧
    0 < a ∧ a < b ∧ 0 < T ∧ Nonempty (TimeGap.Band χ «ω» a b T) ∧
    (∃ t₀ : ℝ, 2 ≤ t₀ ∧ T = t₀+2 ∧
      (∀ t, |t| ≤ t₀ → «ω» t = 1) ∧ (∀ t, 2*t₀ ≤ |t| → «ω» t = 0)) ∧
    0 < τ ∧ Early.Split «ω» α τ T ∧ ContDiff ℝ ∞ α ∧
    (∀ t, |t| ≤ τ → α t = 1) ∧ (∀ t, 2*τ ≤ |t| → α t = 0) ∧
    plateau l (21/16) (23/16) ∧
    (HasCompactSupport l ∧ tsupport l ⊆ Metric.ball (0:Plane) (3/2) ∧
      ∀ x : Plane, ‖x‖ ≤ 5/4 → ∀ᶠ y in 𝓝 x, l y = 1) ∧
    Incoming p.B p.s ∧ PositiveSum p.B ∧
    (∀ q x, x ∈ footprint (p.B q) → ‖x‖ < 2) ∧
    0 < p.δ ∧ 0 < γ₀ ∧ (∀ j, γ₀ ≤ p.gap j) ∧
    (∀ j, ∃ d : ℝ, 0 < d ∧ ∀ x : Plane, ‖x‖ ≤ 2 → Positive (p.z.w j) (p.gauge j) d x) ∧
    ContDiff ℝ ∞ p.φ ∧ HasCompactSupport p.φ ∧ (0:Plane) ∉ tsupport p.φ ∧
    SumAnnulus p.r p.u p.φ ∧ SymbolOf p.P (complexSymbol p.φ) ∧
    0 < C ∧ Late.OrderedFamily p D S₀ a b «ω» α l γ₀ C ∧
    (∀ ℓ : Plane → ℂ, tsupport ℓ ⊆ {ξ : Plane | 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 4} →
      ∀ ζ ∈ tsupport ℓ,
        (∀ x : Plane, ‖x‖ ≤ 3/2 →
          0 < ∑ q : Fin N, p.B q x ((1/2:ℝ) • ζ) * p.B q x ((1/2:ℝ) • ζ)) ∧
        (∀ m ∈ Icc (c/2) (2*u), ∀ᶠ E in 𝓝 (‖(1/2:ℝ) • ζ‖^2/m), χ E = 1)) ∧
    Late.LongJets.Literal p D S₀ a b «ω» α l ∧
    Late.LongJets.Rapid p D S₀ a b «ω» α l γ₀ ∧
    ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Subtype (nearClass S p.δ),
      let j := p.code i
      C1Close (leftAt μ i h) (p.z.w j) (p.z.item j).radius ∧
      C1Close (rightAt μ i h) (p.z.w j) (p.z.item j).radius ∧
      Values (leftAt μ i h) (rightAt μ i h) (c/2) (2*u) ∧
      Late.spectralStep p D S₀ a b «ω» α l γ₀ j i h C k

variable {S : Set Medium} {G U : Set Coeff} {c u L a b S₀ K k₀ d W : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {Y : Radial.Profile} {D : Operators}

theorem Experiment.lemma_4_8_paper (E : Experiment S G U μ Y D c u L S₀ K k₀ d)
    (e : Interior) (q : Homogeneous) : PaperLongFamily S G μ D c u S₀ := by
  intro o
  have hc := E.co.lower
  have hu := hc.trans_le E.co.upper
  obtain ⟨χ,hχ,hbright⟩ := bright_cut (half_pos hc) (show c/2 ≤ 2*u by linarith [E.co.upper])
  obtain ⟨ψ,a,b,ha,hb,h₁,h₂,he⟩ := Early.energy_band hχ.profile
  obtain ⟨T,«ω»,hω,hx,hy,hplate⟩ := TimeGap.shared_plateau E.reference E.physics.spectral
    E.finite E.escape E.physics.radius h₁ h₂
  have hT : 0 < T := by
    by_contra! hz
    have hzero := hω.stop 0 (by simpa using hz)
    exact zero_ne_one (hzero.symm.trans hω.unit)
  have ht := Early.early_pos hc hu
  obtain ⟨α,hα,hα',h₀,hstop⟩ := smooth_split hω ht
  obtain ⟨l,hl⟩ := plateau_exists (by norm_num : (0:ℝ)<21/16) (by norm_num : (21:ℝ)/16<23/16)
  have href := Late.strong_references E.co E.geo ht T
  obtain ⟨M,N,p,hpin⟩ := pinned_plan E.co E.flight.unit hχ href o
  obtain ⟨γ,hγ,hgap⟩ := common_small p.gap (fun j => (p.z.item j).win.gap)
  obtain ⟨R,hR,grad⟩ := E.poisson
  have legs : ∀ {m : ℝ → Plane → ℝ}, Causal.MediumAt U (regularized μ G) m d →
      ∃ B : Symbol, Late.SpectralLeg D m χ «ω» l B S₀ a b T := by
    intro m hm
    exact Late.spectral_leg E.reference E.physics (h₁.band hω) (h₂.band hω) he hx hy
      hm E.size grad hR hl
  obtain ⟨C,hC,hs⟩ := Late.spectral_uniform p E.reference E.co ht le_rfl E.physics
    E.size (h₁.band hω) hα hl hgap E.flight legs
  have ht' (k : ℕ) : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i,
      Late.spectralStep p D S₀ a b «ω» α l (γ/2) (p.code i) i h C k :=
    (hs k).mono fun _ h i => Late.LongJets.narrower p hγ (h i)
  have hw := Late.LongJets.uniform p e q E.physics E.size (h₁.band hω) E.flight hl
    (show ContDiff ℝ 1 α from hα'.of_le (by simp))
  refine ⟨χ,«ω»,α,l,a,b,T,Early.earlyTime c u,γ/2,C,M,N,p,hpin,
    hχ,hbright,ha,hb,hT,⟨h₁.band hω⟩,hplate,ht,hα,hα',h₀,hstop,hl,paper_mask hl,
    p.cover,p.cover.positive_sum,
    fun q x hx => (p.cover.inside q x hx).trans_lt (by norm_num),
    p.index.near,half_pos hγ,fun j => (half_lt_self hγ).le.trans (hgap j),
    fun j => (p.z.item j).positive,
    p.pad.smooth,p.pad.compact,annulus_origin p.r_pos p.pad,p.pad,p.input,hC,
    Late.ordered_family p (half_pos hγ) ht',?_,Late.LongJets.literal p E (h₁.band hω) α l,
    Late.LongJets.rapid p hw hγ hs,?_⟩
  · intro ℓ hℓ ζ hζ
    have hz := target_covers hℓ hζ
    exact ⟨fun x hx => p.cover.positive_sum x hx ζ hz,hbright ζ hz⟩
  intro k
  filter_upwards [ht' k,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds p.index.scale)] with h hg hh hscale i
  have hle := (show h < p.h₀ from hscale).le
  have hnear := p.index.nearby i h hh hle
  exact ⟨hnear.1,hnear.2,(p.index.pair i h hh hle).1.toValues,hg i⟩

theorem lemma_4_8_paper (e : Interior) (q : Homogeneous)
    (o : CoreOptics) (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (ac : Analytical Y) (ha : 0 < a)
    (hb : ∀ n ∈ S, ∀ x, a ≤ n.n x ∧ n.n x ≤ b)
    (he : Escapes S) (hW : 0 ≤ W)
    (hs : (∀ n ∈ S, C11 W n) ∨ (∀ n ∈ S, Sobolev (5/2) W n)) :
    ∃ (D : Operators) (u : ℝ) (U : Set Coeff) (L K : ℝ),
      Experiment S (limits S a b) U stencilLaw Y D a u L 8 K 1 (min a 1/2) ∧
      PaperLongFamily S (limits S a b) stencilLaw D a u 8 := by
  obtain ⟨D,u,U,L,K,E,_⟩ := lemma_4_8 o c hj ac ha hb he hW hs
  exact ⟨D,u,U,L,K,E,E.lemma_4_8_paper e q⟩

#print axioms Experiment.lemma_4_8_paper
#print axioms lemma_4_8_paper
end Helmholtz.Nontrapping.ShellGain.Arc
end

noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Measured
open Set Filter MeasureTheory
open scoped Topology ContDiff Real
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators limits OpticalFacts CoreOptics ClassicalFacts
  Escapes BesselNormalization)
open Helmholtz.P1S4Actual (Pure near)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Concentration.Virial (convergesC1)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Main.Evaluation (Interior Homogeneous)
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 2048

variable {A : Set Medium} {l u M R r b η S τ : ℝ} {Y : Radial.Profile}
    {Z : Set Phase} {B J : Symbol} {χ : ℝ → ℝ}

/-- The three results share the same measurement system, smoothing law,
class of media, observation disk, and physical kernels. The measured
test is available at every prescribed positive band; the long-time
construction selects its own common cutoffs from these data. -/
def JointPaper (A : Set Medium) (l u : ℝ) (Y : Radial.Profile) (Z : Set Phase) :=
  ∃ (S : ℝ) (D : Operators) (V : ℝ), 5 ≤ S ∧ (∀ z ∈ Z, ‖z.1‖+2 ≤ S) ∧
    (∃ (U : Set Arc.Coeff) (J K : ℝ),
      Arc.Experiment A (limits A l u) U Arc.stencilLaw Y D l V J S K 1 (min l 1/2)) ∧
    ComplexGram.PrescribedBand A Z D S ∧
    Arc.PaperLongFamily A (limits A l u) Arc.stencilLaw D l V S ∧
    ∀ w : Arc.Coeff, ContDiff ℝ 1 w →
      (∃ v : ℕ → Medium, (∀ i, v i ∈ A) ∧ convergesC1 (fun i => (v i).n) w) →
      ∀ (a b : ℝ) (χ : ℝ → ℝ), TimeGap.Energy χ a b →
        PaperAt D Arc.stencilLaw A w Z χ S a b

theorem MeasuredFamily.joint_paper (h : MeasuredFamily A l u Y Z)
    (e : Interior) (q : Homogeneous)
    (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) : JointPaper A l u Y Z := by
  obtain ⟨S,D,V,hs,hZ,⟨U,J,K,E⟩,gram,_,test⟩ := h.joint hk hz
  exact ⟨S,D,V,hs,hZ,⟨U,J,K,E⟩,ComplexGram.lemma_4_6_band gram E hZ,
    E.lemma_4_8_paper e q,fun w hd hc a b χ hχ => (test w hd hc a b χ hχ).2.2⟩

theorem lemmas_4_6_to_8 (e : Interior) (q : Homogeneous) {Q : Quantizer} (o : CoreOptics) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (p : Fixed.Left Q) (z : Fixed.Composition Q)
    (f : Fixed.Functional Q) (t : Fixed.ScalarTaylor) (lo : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ F, HankelProfile 1 (Y 0) F)
    (hl : 0 < l) (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) (he : Escapes A)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hp : ∀ n ∈ A, Sobolev (5/2) R n ∨ C11 M n)
    (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) :
    JointPaper A l u Y Z :=
  (lemma_4_7 o c hj p z f t lo speed lap spec hankel hl hu he hM hR hp hk hz).joint_paper e q hk hz

#print axioms MeasuredFamily.joint_paper
#print axioms lemmas_4_6_to_8
end Helmholtz.Nontrapping.ShellGain.Measured
end
