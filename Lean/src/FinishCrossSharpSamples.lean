import WFB3FinishSamples
import WFB3ArcContinuity

/-!
main.tex 2084–2095. Class C. Replace the exceptional cover by the
actual set of violating pairs, retaining both size estimates and the
same constant. The good pairs have more than half the full arclength
area. The media differ at a point inside their prescribed support.
-/
noncomputable section
namespace Helmholtz.Main
open Set Filter MeasureTheory Metric
open scoped Real ENNReal
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.Concentration.P1S5Geometry (arcSquare arcDistance arc_continuous)
open Helmholtz.Concentration.BTwo.Ge.BVP (PathOmega SmoothInitialValue)
set_option maxHeartbeats 2000000

variable {B ε β : ℝ} {l : ℕ} {u v : Medium}

/-- A positive energy difference cannot be an artefact of the choice of representatives. -/
theorem small_point_separation (hu : u ∈ smallClass l β ε) (hv : v ∈ smallClass l β ε)
    (he : 0 < energyError u v) :
    ∃ x ∈ closedBall (0:Plane) (1/2), u.n x ≠ v.n x := by
  by_contra! h
  have ha (x) : u.n x = v.n x := by
    by_cases hx : x ∈ closedBall (0:Plane) (1/2)
    · exact h x hx
    have away (w : Medium) (hw : w ∈ smallClass l β ε) : w.n x = 1 := by
      by_contra hn
      have ht : x ∈ tsupport (fun y => w.n y - 1) :=
        subset_closure (show x ∈ Function.support (fun y => w.n y - 1) from sub_ne_zero.mpr hn)
      exact hx (hw.1 ht)
    exact (away u hu).trans (away v hv).symm
  have hl : u.l2 = v.l2 := by
    apply Lp.ext
    filter_upwards [u.l2_ae,v.l2_ae] with x hx hy
    rw [hx,hy,ha x]
  simp [energyError,hl] at he

theorem arc_full_area (hb : 0 < B) :
    volume (arcSquare B) = ENNReal.ofReal ((2*π*B)^2) := by
  rw [arcSquare,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,
    sub_zero,← ENNReal.ofReal_mul (by positivity),sq]

def violatingPairs (B : ℝ) (u v : Medium) (r : ℝ) :=
  {q ∈ arcSquare B | r < |arcDistance B u q - arcDistance B v q|}

theorem measurable_violations (hb : 0 < B) (u v : Medium) (r : ℝ) :
    MeasurableSet (violatingPairs B u v r) := by
  have hc := ((arc_continuous hb u).sub (arc_continuous hb v)).abs
  exact (measurableSet_Ico.prod measurableSet_Ico).inter
    (isOpen_lt continuous_const hc).measurableSet

theorem many_good_pairs {E : Set (ℝ × ℝ)} {r : ℝ} (hb : 0 < B)
    (hr : 0 ≤ r) (hr' : r < (2*π*B)^2/2) (hE : volume E ≤ ENNReal.ofReal r) :
    ENNReal.ofReal ((2*π*B)^2/2) < volume (arcSquare B \ E) := by
  by_contra! h
  have hs : arcSquare B ⊆ E ∪ (arcSquare B \ E) := by
    intro x hx
    by_cases he : x ∈ E
    · exact Or.inl he
    exact Or.inr ⟨hx,he⟩
  have ha := (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add hE h))
  rw [arc_full_area hb,← ENNReal.ofReal_add hr (by positivity)] at ha
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (by positivity)] at he
  linarith

theorem lemma_5_9_exact (ho : PathOmega) (hv' : SmoothInitialValue)
    (hB : 1 ≤ B) (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) :
    let m := (l:ℝ)+β
    ∀ M : ℝ, 0 < M → ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧
      ∀ h ∈ Ioo 0 h₀, ∃ u ∈ smallClass l β ε, ∃ v ∈ smallClass l β ε,
        (∃ x ∈ closedBall (0:Plane) (1/2), u.n x ≠ v.n x) ∧
        max (twoSize u) (twoSize v) ≤ C*h^(m-2) ∧
        c*h^m ≤ uniformError u v ∧ c*h^(m+1/2) ≤ energyError u v ∧
        let E := violatingPairs B u v (C*h^M)
        MeasurableSet E ∧ volume E ≤ ENNReal.ofReal (C*h^2) ∧
        ENNReal.ofReal ((2*π*B)^2/2) < volume (arcSquare B \ E) ∧
          ∀ q ∈ arcSquare B, q ∉ E → |arcDistance B u q - arcDistance B v q| ≤ C*h^M := by
  dsimp only
  intro M hM
  obtain ⟨c,C,h₀,hc,hC,hh₀,H⟩ := lemma_5_9_physical ho hv' hB hm hb hv he M hM
  have hb' := zero_lt_one.trans_le hB
  let R := (2*π*B)^2/2
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨c,C,min h₀ (min 1 (R/C)),hc,hC,lt_min hh₀ (lt_min one_pos (div_pos hR hC)),?_⟩
  intro h hh
  have h₁ := hh.1
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp hh.2
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp h₃
  obtain ⟨u,hu,v,hv',hs,hm',hg,U,_,_,hU,hg'⟩ := H h ⟨h₁,h₂⟩
  have harea : C*h^2 < R := calc
    C*h^2 ≤ C*h := mul_le_mul_of_nonneg_left (by nlinarith) hC.le
    _ < R := by rw [mul_comm]; exact (lt_div_iff₀ hC).mp h₅
  have hs' : violatingPairs B u v (C*h^M) ⊆ U := by
    intro q hq
    by_contra he
    exact (not_lt_of_ge (hg' q hq.1 he)) hq.2
  have harr := (measure_mono hs').trans hU
  exact ⟨u,hu,v,hv',small_point_separation hu hv'
    ((mul_pos hc (Real.rpow_pos_of_pos h₁ _)).trans_le hg),hs,hm',hg,
    measurable_violations hb' _ _ _,harr,many_good_pairs hb' (by positivity) harea harr,
    fun q hq hn => le_of_not_gt (fun ht => hn ⟨hq,ht⟩)⟩

#print axioms small_point_separation
#print axioms arc_full_area
#print axioms measurable_violations
#print axioms many_good_pairs
#print axioms lemma_5_9_exact
end Helmholtz.Main
end
