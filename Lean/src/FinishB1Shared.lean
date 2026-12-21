import FinishB1Collar
import FinishB1PhaseBand
import FinishB3Observation

/-! A direct derivation of Lemma 5.4 on the very circle selected for
Lemmas 5.1–5.3. The proof requires neither a normal-operator estimate
nor a bound for the half-order distance. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Metric
open Helmholtz.Data (Medium Plane Forward energyError mismatch mismatch_nonneg)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.P1S5Prior (covers media media_spec)
open Helmholtz.HourD (ClassicalFacts CoreOptics BesselNormalization geometry_simple)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Simple.PhaseLift (Signal)
open Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.ContinuousBand
open Helmholtz.Simple.OpticalEstimate
open Helmholtz.Simple.OpticalComparison (period opticalL2)
open Helmholtz.Simple.Upper.Uniform (layout ActualRemainder RealCoefficients
  exactRemainder reference_times pair_ball)
open Defect (pole pole_norm)
open Defect.Cone
open scoped Real ContDiff
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {H : Radial.Profile}
    {γ A m β ε : ℝ} {l : ℕ} {F : Forward} {d : Collar hs γ} {q : Observation}

theorem read_boundary (h : RealCoefficients d) :
    let s := reference d
    ∃ c B : ℝ, 0 < c ∧ ∀ n ∈ S, ∀ (k C U : ℝ) (q : Observation),
      ActualRemainder d q C U n k →
      ∃ (a b : PhaseLift.Phase) (R : Signal),
        expansionOn (PhaseLift.Single.separated s.b (4*(layout d).r)) k c B (times s n) a b
          (nearObservation q.green n s.b k) R ∧
        remBound (period s.b) k C (PhaseLift.Single.separated s.b (4*(layout d).r)) R := by
  let s := reference d
  let g := layout d
  obtain ⟨φ,a,b,c,hc,_,_,hb,h⟩ := h
  obtain ⟨B,_,hB⟩ := hb.step.1
  refine ⟨c,B,hc,?_⟩
  intro n hn k C U q hr
  let i : S := ⟨n,hn⟩
  refine ⟨Uniform.boundaryBase s n,Uniform.boundaryCorrection s n,
    fun u t => exactRemainder s q n k (pole s u) t,?_,hr.2.1⟩
  intro z hz
  have hv : 4*g.r ≤ ‖pole s z.1-pole s z.2‖ := by rw [← dist_eq_norm]; exact hz
  have hp : Uniform.ObservationPair d (pole s z.1) z.2 := Or.inr ⟨pole_norm s _,hv⟩
  obtain ⟨_,h₀,ha,ht,_⟩ := h i _ _ hp
  have hj := pair_ball ((pole_norm s z.2).trans_lt (Recorded.size g))
    ((pole_norm s z.1).trans_lt (Recorded.size g))
  have h₁ : |b i (pole s z.2,pole s z.1)| ≤ B := by simpa using hB i _ hj
  rw [ht] at h₁
  exact ⟨h₀.trans_eq ha,h₁,hr.1 _ _ hp⟩

def ClippingAt (s : Survey) (S : Set Medium) (F : Forward) (m : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ k : ℝ, 1 ≤ k →
    let w := timeGap s a b
    let D := mismatch F a b k+k⁻¹
    let Z := twoNorm (period s.b) w
    Z ≤ C * (D/k + D^(m+1)) ∧ energyError a b ≤ C*Z^((4:ℝ)/5) ∧
      SplitAt (period s.b) k D m C w

theorem CommonCircle.clip (h : CommonCircle d q F) (hg : Helmholtz.HourD.Geometry S)
    {p : Observation} (ht : GeometricTimes (reference d) p S m) (hm : 5 ≤ m) :
    ClippingAt (reference d) S F m := by
  let s := reference d
  let r := 4*(layout d).r
  obtain ⟨hs,hρ,hf,hreal,C,U,_,_,hu⟩ := h
  obtain ⟨_,_,D,_,_,hD,_,hD'⟩ := hf
  obtain ⟨E,hE,hE'⟩ := hD' 1 one_pos
  obtain ⟨c,B,hc,hb⟩ := read_boundary hreal
  obtain ⟨_,M,_,_,_,hM,_⟩ := hg
  let v := enlarged s p M
  let L := wholeCost p.degree p.β s.b v.H v.W v.M c B C D E (M+1)
  have hL : L ≤ max 1 L := le_max_right _ _
  refine ⟨max 1 L,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro a ha b hb' k hk
  have hk' := zero_lt_one.trans_le hk
  have hη := mismatch_nonneg F a b k
  have hp := add_pos_of_nonneg_of_pos hη (inv_pos.mpr hk')
  obtain ⟨hi,_,hbound,_⟩ := hE' k hk a ha b hb'
  have hdata : measureCost (period s.b) (nearObservation q.green a s.b k)
      (nearObservation q.green b s.b k) ≤ (D*mismatch F a b k+E/k*energyError a b)^2 := by
    rw [Real.rpow_neg_one,← div_eq_mul_inv] at hbound
    exact (Real.sqrt_le_iff.mp hbound).2
  obtain ⟨A,f,R,hA,hR⟩ := hb a ha k C U q ((hu a ha).2.1 k hk)
  obtain ⟨A',f',R',hA',hR'⟩ := hb b hb' k C U q ((hu b hb').2.1 k hk)
  obtain ⟨hw,hh,hw'⟩ := (ht.time a ha).bounds (ht.time b hb') (hM a ha).2.2 (hM b hb').2.2
  have hshort := short_same hρ (hu a ha).1 (hu b hb').1
  have he (t : ℝ) : times s a t t = times s b t t :=
    hshort (t,t) (by simpa only [away,mem_setOf_eq,dist_self,not_le] using hρ)
  have hupper : UpperPair s.b (M+1) a b := fun z _ =>
    ⟨sub_le_iff_le_add.mp ((le_abs_self _).trans ((hM a ha).2.2 z)),
      sub_le_iff_le_add.mp ((le_abs_self _).trans ((hM b hb').2.2 z))⟩
  have hd : IsDifference (contrast a b) a b := ⟨contrast_ae a b,contrast_supported a b⟩
  have hrig : 2*π*‖opticalL2 a s.b - opticalL2 b s.b‖^2 ≤
      PhaseLift.energy (period s.b) (PhaseLift.tangent (timeGap s a b)) := by
    rw [← Rigidity.optical_contrast]
    exact (hu a ha).2.2 b hb'
  obtain ⟨_,hy,hx,hsp⟩ := PhaseLift.Single.phaseband hs p.hβ v.hH v.hW v.hM
    (hm.trans_eq ht.exponent) hc hD.le hE.le hupper hd hk' hη hw hh (time_period s a b)
    hw' he (away_measurable (boundary_continuous s.b) r) hshort hA hA' hi hR hR' hdata hrig
  dsimp only
  rw [ht.exponent]
  exact ⟨hy.trans (mul_le_mul_of_nonneg_right hL (by positivity)),
    hx.trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (two_nonneg _ _) _)),
    hsp.grow hk' hp hL⟩

theorem Collar.lemmas_5_1_to_4 (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) (o : CoreOptics) (fo : OpticalFormulas H)
    (hn : NormalVariationFormula) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (h₂ : TwoOrders H) (f : ForwardProblem S F) (hr : S ⊆ Diff.regular l β ε)
    (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    ∃ q : Observation, CommonCircle d (canonicalObservationE c h₂ q) F ∧
      ClippingAt (reference d) S F ((l:ℝ)+β) := by
  obtain ⟨q,hq⟩ := d.common_circle hne hf o fo hn c hj h₂ f
  obtain ⟨p,hp,hreg,htop⟩ := reference_times d hne hf hr hb hu hm
  have ht : GeometricTimes (reference d) p S ((l:ℝ)+β) := by
    refine ⟨hp,?_⟩
    intro n hmem
    refine ⟨hreg n hmem,htop n hmem,?_⟩
    obtain ⟨a,rfl⟩ := covers hs hmem
    exact ⟨_,(Pencil.smooth (d.simple a) (media_spec hs a).2.2.1).exit
      ((reference d).hd.trans (reference d).hb) (by change 1+γ < 1+4*γ; linarith [d.pos])⟩
  exact ⟨q,hq,hq.clip (geometry_simple o.expand hs) ht hm⟩

theorem lemmas_5_1_to_4 (hs : SimpleFamily S) (hne : S.Nonempty)
    (hf : SmoothBound S A) (o : CoreOptics) (fo : OpticalFormulas H)
    (hn : NormalVariationFormula) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (h₂ : TwoOrders H) (f : ForwardProblem S F) (hr : S ⊆ Diff.regular l β ε)
    (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    ∃ (γ : ℝ) (d : Collar hs γ) (q : Observation),
      CommonCircle d (canonicalObservationE c h₂ q) F ∧
      ClippingAt (reference d) S F ((l:ℝ)+β) := by
  obtain ⟨γ,d⟩ := collar_exists hs hne
  exact ⟨γ,d,d.lemmas_5_1_to_4 hne hf o fo hn c hj h₂ f hr hb hu hm⟩

#print axioms lemmas_5_1_to_4
#print axioms read_boundary
#print axioms CommonCircle.clip
#print axioms Collar.lemmas_5_1_to_4
end Helmholtz.Simple.Upper.Incoming.Boundary
end
