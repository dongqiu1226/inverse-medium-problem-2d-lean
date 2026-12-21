import NextB3Normalize

/-! Construct the exact and auxiliary Morse data from the two phase
jets. The auxiliary integral uses exactly the same transformed amplitude.
No matching of arclength and angle cutoff derivatives is required. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1500000

variable {L D sep z T M H c : ℝ} {s : Stage L} {w : Windows L s.toScale.core sep}
  {a : ℝ → ℝ} {b : ℝ → ℂ} {U : ArcParam} {F : Optics} {q : PairX} {e : Bool}

structure Caps (s : Stage L) (D T M : ℝ) : Prop where
  phase : s.β ≤ M
  bare : T ≤ M
  leading : leadCap T s.W ≤ M
  large : (2*D)*leadCap T s.W ≤ M
  corrected : corrCap T s.W ≤ M

theorem caps_exist (s : Stage L) (D T : ℝ) : ∃ M, Caps s D T M := by
  let K := leadCap T s.W
  let h := max (max s.β T) (max (max K (2*D*K)) (corrCap T s.W))
  exact ⟨h,⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans (le_max_right _ _)⟩⟩

structure Focus (s : Stage L) (w : Windows L s.toScale.core sep)
    (F : Optics) (q : PairX) (e : Bool) (z D H c : ℝ) : Prop where
  near : chord L z (F.endpoint q e) < 2*w.η
  other : sep ≤ chord L (F.endpoint q e) (F.endpoint q (!e))
  pair : Distinct D q
  critical : deriv (reducedPhase F q) (F.endpoint q e) = 0
  curvature : c ≤ F.hess q e
  positive : 0 < c
  height : 3*s.α ≤ c*s.m^2
  four : Controlled 4 H (reducedPhase F q)
  pull : composeCost H s.W 4 ≤ s.β

structure Localized (w : Windows L s.toScale.core sep) (z T : ℝ)
    (a : ℝ → ℝ) (b : ℝ → ℂ) : Prop where
  realJet : Controlled 3 T a
  complexJet : Controlled 1 T b
  realCut : tsupport a ⊆ patch L w.δ z
  complexCut : tsupport b ⊆ patch L w.δ z

def atPoint (F : Optics) (q : PairX) (e : Bool) (U : ArcParam) :=
  orient U (reducedPhase F q) (F.endpoint q e)

namespace Focus

variable (h : Focus s w F q e z D H c)
  (hM : Caps s D T M) (hA : Localized (s:=s) w z T a b)
include h

theorem bounded_gap : gapRadius q ≤ 2*D := by
  have hx : ‖q.1‖ < D := by simpa using h.pair.1
  have hy : ‖q.2‖ < D := by simpa using h.pair.2.1
  exact (norm_sub_le q.1 q.2).trans (by linarith)

theorem valid (hU : s.toScale.Speed U) : Elevated s (atPoint F q e U) :=
  elevate h.four hU h.positive h.critical (by rw [reduced_hess]; exact h.curvature)
    h.height h.pull

theorem raw : Continuous (F.phase q) := by
  have he : F.phase q = fun x => reducedPhase F q x * gapRadius q := by
    funext x
    exact (div_mul_cancel₀ _ h.pair.gap.ne').symm
  rw [he]
  exact h.four.cont.mul continuous_const

include hM hA
def chartAt (hU : s.toScale.Speed U) : Rechart F q a b L s.R s.α s.β s.u M where
  e := e
  σ := signAt (reducedPhase F q) (F.endpoint q e)
  param := U
  p := (h.valid hU).morse
  J := sample (d2 (atPoint F q e U))
  A := sample (U.ampl a (F.endpoint q e))
  G := deriv (U.corr b (F.endpoint q e))
  outside := image_eq_zero_of_notMem_tsupport (show F.endpoint q (!e) ∉ tsupport a from
    fun hx => w.opposite h.near h.other (hA.realCut hx))
  hessian := by
    change d2 (atPoint F q e U) 0 = _
    rw [atPoint,(orient_zero h.four hU.1 h.critical).2,reduced_hess]
  sign := sign_norm _ _
  cut := (Scale.support w hU (h.valid hU).morse h.near hA.realCut hA.complexCut).1
  travel := h.raw
  phase := fun x _ => reverse_orient U (reducedPhase F q) (F.endpoint q e) x
  hjet := sample_whole (ctrl_d2 (h.valid hU).1) _
  hval := rfl
  ajet := sample_whole (ctrl_ampl hA.realJet hU.1 _).down _
  aval := fun _ => rfl
  left := (Scale.support w hU (h.valid hU).morse h.near hA.realCut hA.complexCut).2.1
  right := (Scale.support w hU (h.valid hU).morse h.near hA.realCut hA.complexCut).2.2
  hcap := sample_bound (ctrl_d2 (h.valid hU).1) hM.phase _
  acap := sample_bound (ctrl_ampl hA.realJet hU.1 _).down hM.leading _
  correction := sample_corrector (ctrl_corr hA.complexJet hU.1 _) hM.corrected _

theorem arc (h₅ : Controlled 5 (s.β/gapRadius q) (reducedPhase F q)) :
    ∃ X : Rechart F q a b L s.R s.α s.β s.u M,
      Weighted s.R M (gapRadius q) X.J ∧ Weighted s.R M (gapRadius q) X.A := by
  refine ⟨h.chartAt hM hA s.toScale.plain,?_,?_⟩
  · have h' : Controlled 5 (s.β/gapRadius q) (atPoint F q e ArcParam.straight) :=
      ctrl_sign (sign_norm _ _) (ctrl_shift h₅ (F.endpoint q e))
    exact weighted_d2 (h.valid s.toScale.plain).1 h' hM.phase hM.phase h.pair.gap _
  have ha := ctrl_ampl hA.realJet s.toScale.plain.1 (F.endpoint q e)
  have hK := (norm_nonneg _).trans (ha.value 0)
  exact sample_weight ha hM.leading h.pair.gap.le
    ((mul_le_mul_of_nonneg_right h.bounded_gap hK).trans hM.large) _

theorem angle (hU : s.toScale.Speed U) {g : ℝ → ℝ}
    (hg : Controlled 5 s.β g)
    (hh : Controlled 3 (s.β*gapRadius q) (fun x => atPoint F q e U x-g x))
    (hρ : s.β*gapRadius q ≤ s.α) :
    ∃ X : Rechart F q a b L s.R s.α s.β s.u M,
      Reference s.R s.α s.β s.u M (gapRadius q) X.J X.A := by
  let p := tangentFree s hg.down (compare_zero (h.valid hU) hg.down hh hρ)
  have ha := ctrl_ampl hA.realJet hU.1 (F.endpoint q e)
  obtain ⟨_,hl,hr⟩ := Scale.support w hU p h.near hA.realCut hA.complexCut
  exact ⟨h.chartAt hM hA hU,p,sample (d2 g),sample (U.ampl a (F.endpoint q e)),
    sample_whole (ctrl_d2 hg.down) _,rfl,sample_whole ha.down _,hl,hr,
    sample_weight (ctrl_d2 hg) hM.phase zero_le_one (by simpa using hM.phase) _,
    sample_weight ha hM.leading zero_le_one (by simpa using hM.leading) _,
    compare_d2 (h.valid hU).1 hg.down hh hM.phase hM.phase h.pair.gap.le _,
    sample_near ha.down hM.leading h.pair.gap.le _⟩
end Focus

#print axioms caps_exist
#print axioms Focus.chartAt
#print axioms Focus.arc
#print axioms Focus.angle
end Helmholtz.Simple.Upper.Adaptive
end
