import FinishB3Small
import FinishB3Coefficients
import FinishB1Polar
import FinishB1Launch
import FinishB4Open

/-! Standalone forms of Lemmas 5.6 and 5.7. In the first estimate the
two amplitudes are arbitrary real C³ and complex C¹ periodic functions
supported in one small arc. The second estimate uses every supported
real L² class, not just the difference of two coefficients. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open Helmholtz.Simple.Diff.Smoothing (SmoothBound simple_open)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (LinearPeano)
open Incoming Incoming.Boundary MeasureTheory Set Filter Metric
open scoped ContDiff Real
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {s : Survey} {S : Set Medium} {hs : SimpleFamily S} {γ A : ℝ}

/-- The boundary variable ranges over one period of length 2πb.
The condition 1 ≤ kρ occurs in FinitePhase, after choosing the pair. -/
def ShortArcs (s : Survey) (S : Set Medium) :=
  ∀ T : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ n ∈ S, ∀ k : ℝ,
    FinitePhase (s.model n) (patch (arclength s.b) s.δ) s.D (arclength s.b) k T C

/-- Same survey, same optical coefficients, both conclusions of 5.7. -/
def NormalTests (s : Survey) (S : Set Medium) :=
  ∃ D : ℝ, 0 < D ∧ ∀ n ∈ S, ∀ k : ℝ, 1 ≤ k →
    ∀ v : Contrast, Supported v →
    let Z₀ := observed (s.model n) s.D (arclength s.b) k v
    negativeHalf v ≤ D*(Z₀+k^(-(1/2:ℝ))*‖v‖) ∧
    ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂(volume : Measure Plane), |v x| ≤ M) →
      ∀ g : Scalar, ContDiff ℝ ∞ g → tsupport g ⊆ ball (0:Plane) s.D →
        |∫ x : Plane, (∫ z : Plane, (2/s.j n x z)*v z)*g x| ≤
          D*Z₀*Real.sqrt (testRiesz g)+D*k⁻¹*M*(∫ x, |g x|)

theorem lemma_5_6 (h : s.Valid S) : ShortArcs s S := by
  intro T
  let T₀ := max T 1
  have hT : 0 < T₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hle : T ≤ T₀ := le_max_left _ _
  obtain ⟨z,hz⟩ := h.charts T₀ hT
  obtain ⟨C,hC,hw⟩ := finite_from_charts s.hd h.fresnel z
  let U := Arc.smallCost (2*s.D) (arclength s.b) T₀ C
  refine ⟨max C U,hC.trans_le (le_max_left _ _),?_⟩
  intro n hn k q hq hl i a b ha hb ha' hb' hs' ht'
  have ha₀ := ha.mono hle
  have hb₀ := hb.mono hle
  have hv := hw (h.periodic n hn) (hz n hn)
  have hp := (Arc.remainder_pos hq.gap hl).le
  rcases le_total 1 k with hk|hk
  · exact (hv k hk q hq hl i a b ha₀ hb₀ ha' hb' hs' ht').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  have hR : gapRadius q ≤ 2*s.D := by
    have hx := mem_ball_zero_iff.mp hq.1
    have hy := mem_ball_zero_iff.mp hq.2.1
    exact (norm_sub_le q.1 q.2).trans (by linarith)
  have h₁ : 1 ≤ 1*gapRadius q :=
    hl.trans (mul_le_mul_of_nonneg_right hk hq.gap.le)
  have he := hv 1 le_rfl q hq h₁ i a b ha₀ hb₀ ha' hb' hs' ht'
  exact (Arc.low hT hC hq.gap hR hl hk ha₀ hb₀ he).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

theorem lemma_5_7 (h : s.Valid S) : NormalTests s S := by
  obtain ⟨T,hT,ht⟩ := stationary_physical (A:=s.A) s.hd s.hb s.hc s.hδ h.rays
  obtain ⟨C,hC,h₆⟩ := lemma_5_6 h T
  obtain ⟨D,hD,hd⟩ := ht C hC.le
  refine ⟨D,hD,?_⟩
  intro n hn k hk
  exact hd n hn (s.entry n) (s.center n) (h.null n hn) (h.crossing n hn)
    (h.change n hn) (h.incoming n hn) (s.j n) (s.correct n) (s.cosine n) (s.endpoint n)
    (h.jets n hn) (h.periodic n hn) (h.geom n hn) (h.polar n hn) (h.orientation n hn)
    k hk (h₆ n hn k)

/-- Specialize the universal almost-everywhere bound to the essential
supremum of v. The contrast is still an arbitrary real L² class. -/
theorem NormalTests.linf (h : NormalTests s S) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ∈ S, ∀ k : ℝ, 1 ≤ k →
      ∀ v : Contrast, Supported v →
      let Z₀ := observed (s.model n) s.D (arclength s.b) k v
      negativeHalf v ≤ D*(Z₀+k^(-(1/2:ℝ))*‖v‖) ∧
      (MemLp (fun x => v x) ⊤ (volume : Measure Plane) →
        ∀ g : Scalar, ContDiff ℝ ∞ g → tsupport g ⊆ ball (0:Plane) s.D →
          |∫ x : Plane, (∫ z : Plane, (2/s.j n x z)*v z)*g x| ≤
            D*Z₀*Real.sqrt (testRiesz g) +
              D*k⁻¹*(eLpNorm (fun x => v x) ⊤ volume).toReal*(∫ x, |g x|)) := by
  obtain ⟨D,hD,hv⟩ := h
  refine ⟨D,hD,?_⟩
  intro n hn k hk v hs
  obtain ⟨h₁,h₂⟩ := hv n hn k hk v hs
  refine ⟨h₁,fun hb => h₂ _ ENNReal.toReal_nonneg ?_⟩
  have hh := ae_le_lpNorm_exponent_top hb
  rw [← toReal_eLpNorm hb.aestronglyMeasurable] at hh
  simpa only [Real.norm_eq_abs] using hh

theorem valid_stationary (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) (hp : LinearPeano)
    (hj : JacobiSignFormula) (hn : NormalVariationFormula)
    (hw : PolarJacobiFormula) (hl : SantaloIdentity)
    (hF : FiniteMorse.RealArc.FresnelLimit) :
    ∃ c M δ, ∃ hc : 0 < c, ∃ hδ : 0 < δ,
      ((instrument γ c M d.pos hc).withPatch δ hδ).Valid S := by
  have polar := d.polar hj (d.jets hne)
  obtain ⟨c,M,hc,⟨cy⟩,⟨w⟩⟩ := (reference_bounds d hne hf).choose hne polar hn hw hl
    (d.launch (simple_open hp) hl)
  obtain ⟨δ,hδ,hv⟩ :=
    w.phase.stationary cy hF w.edges w.measurable w.periodic w.order
  exact ⟨c,M,δ,hc,hδ,hv.valid (cy.repatch hδ)⟩

theorem short_and_stationary (hs : SimpleFamily S) (hf : SmoothBound S A)
    (hp : LinearPeano) (hj : JacobiSignFormula) (hn : NormalVariationFormula)
    (hw : PolarJacobiFormula) (hl : SantaloIdentity) (hF : FiniteMorse.RealArc.FresnelLimit) :
    ∃ γ c M δ, ∃ hg : 0 < γ, ∃ hc : 0 < c, ∃ hδ : 0 < δ,
      let s := (instrument γ c M hg hc).withPatch δ hδ
      ShortArcs s S ∧ NormalTests s S := by
  rcases S.eq_empty_or_nonempty with he|hne
  · subst S
    refine ⟨1,1,1,1,one_pos,one_pos,one_pos,?_,?_⟩
    · exact fun _ => ⟨1,one_pos,fun _ hn => False.elim hn⟩
    exact ⟨1,one_pos,fun _ hn => False.elim hn⟩
  obtain ⟨γ,d⟩ := collar_exists hs hne
  obtain ⟨c,M,δ,hc,hδ,h⟩ := valid_stationary d hne hf hp hj hn hw hl hF
  exact ⟨γ,c,M,δ,d.pos,hc,hδ,lemma_5_6 h,lemma_5_7 h⟩

#print axioms lemma_5_6
#print axioms lemma_5_7
#print axioms NormalTests.linf
#print axioms short_and_stationary
end Helmholtz.Simple.Upper.Uniform
end
