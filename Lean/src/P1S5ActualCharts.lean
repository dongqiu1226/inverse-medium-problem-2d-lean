import P1S5OuterStable
import P1S5OuterAngles
import P1S5ChordLift
import Helmholtz.P1S5GraphCharts

/-!
Class C. Lemma 5.9, source/main.tex 3221–3226.
Build the four sheets for the physical observation angles. The
smallness threshold and offset bound use the estimates of
OuOuterTransfer and OuInnerOffset, now for the actual line charts.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.Concentration.Lines.Endpoint
open Helmholtz.Concentration.MetricPair Helmholtz.P1ChordArea
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1450000

variable {n : Medium} {B e : ℝ} {L : ℝ≥0}

def admissibleSize (B : ℝ) :=
  min (1/2) (min ((1/30)/(6*(8*B)^2)) (1/(8*(window B)^2*12*(8*B)^2)))

theorem admissibleSize_pos (hb : 1 ≤ B) : 0 < admissibleSize B := by
  have hb' : 0 < B := by linarith
  have hw : 0 < window B := by unfold window; linarith
  unfold admissibleSize
  positivity

theorem admissibleSize_le (hb : 1 ≤ B) (he : e ≤ admissibleSize B) :
    e ≤ 1/2 ∧ 6*e*(8*B)^2 ≤ 1/30 ∧ 8*(window B)^2*(12*e*(8*B)^2) ≤ 1 := by
  have hb' : 0 < B := by linarith
  have hw : 0 < window B := by unfold window; linarith
  simp only [admissibleSize,le_min_iff] at he
  refine ⟨he.1,?_,?_⟩
  · have h := (le_div_iff₀ (by positivity : 0 < 6*(8*B)^2)).mp he.2.1
    linarith
  · have h := (le_div_iff₀ (by positivity : 0 < 8*(window B)^2*12*(8*B)^2)).mp he.2.2
    linarith


theorem intercept_affine {z w : Plane} {θ : ℝ} (ha : aligned z w θ) (u : ℝ) :
    intercept (z + u • (w-z)) θ = intercept z θ := by
  have h := common_intercept ha
  unfold intercept at h ⊢
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  linear_combination u * h

theorem intercept_bound (z : Plane) (θ : ℝ) : |intercept z θ| ≤ ‖z‖ := by
  have h := orthogonal_split z θ
  nlinarith [sq_abs (intercept z θ),sq_nonneg (along z θ),norm_nonneg z]

theorem passage_offset (g : Minimizer n B) (hn : closeTwo n e) (he : e ≤ 1/2)
    (ht : 6*e*(8*B)^2 ≤ 1/30) (p : Passage g.toRay) :
    p.middle.x 0 ≠ p.middle.x 1 ∧
      ∀ θ, aligned (p.middle.x 0) (p.middle.x 1) θ →
        |intercept (p.middle.x 0) θ| ≤ 1/5 := by
  let u := p.parameter p.c
  have hu : u ∈ seg := Ioo_subset_Icc_self p.middle_time
  have hv : ∀ t, ‖p.middle.v t‖ ≤ 8*B :=
    g.speed_reparam hn he p.left (sub_nonneg.mp p.gap.le) p.right
  have he0 := hn.sign
  have ha := p.middle.affine_error (by positivity : 0 ≤ 3*e*(8*B)^2)
    (p.middle.accel_cap hn he hv) hu
  let z := p.middle.x 0 + u • (p.middle.x 1 - p.middle.x 0)
  have hz : ‖z‖ ≤ 1/5 := by
    have h1 : ‖p.middle.x u-z‖ ≤ 2*(3*e*(8*B)^2) := by
      rw [show p.middle.x u - z = p.middle.x u-p.middle.x 0-
        u • (p.middle.x 1-p.middle.x 0) by unfold z; abel]
      exact ha
    have h2 : ‖p.middle.x u‖ < 1/6 := p.middle_hits
    rw [norm_sub_rev] at h1
    linarith [norm_sub_norm_le z (p.middle.x u)]
  constructor
  · intro heq
    have he' : z = p.middle.x 0 := by simp [z,heq]
    rw [he',p.middle_first] at hz
    norm_num at hz
  intro θ hθ
  rw [← intercept_affine hθ u]
  exact (intercept_bound z θ).trans hz


theorem passage_chord (g : Minimizer n B) (hn : closeTwo n e)
    (hb : 1 ≤ B) (he : e ≤ admissibleSize B) (p : Passage g.toRay) :
    ∃ z ∈ valid, start z = g.x p.s ∧ finish z = g.x p.t := by
  obtain ⟨h₁,h₂,_⟩ := admissibleSize_le hb he
  obtain ⟨hn',ha⟩ := passage_offset g hn h₁ h₂ p
  have h := choose_chord p.middle_first p.middle_last hn' ha
  simpa only [Passage.middle,Ray.reparam_first,Ray.reparam_last] using h

def rayRelation (B : ℝ) (n : Medium) (i : Sheet) (z x : Pair) :=
  belongs i x ∧ z ∈ valid ∧ ∃ (g : Minimizer n B) (p : Passage g.toRay),
    g.x 0 = outerPoint B x.1 ∧ g.x 1 = outerPoint B x.2 ∧
    start z = g.x p.s ∧ finish z = g.x p.t

def chartRate (B : ℝ) (L : ℝ≥0) :=
  Real.pi/2 * (extensionCost (window B) (8*B) * (2*(L:ℝ)))

theorem extension_nonneg (hb : 1 ≤ B) : 0 ≤ extensionCost (window B) (8*B) := by
  have hw : 1 ≤ window B := by unfold window;linarith
  have hh := stableConst_pos hw
  have hh' : 0 < B := by linarith
  have hw' : 0 < window B := by linarith
  unfold extensionCost
  positivity

theorem chart_nonneg (hb : 1 ≤ B) (L : ℝ≥0) : 0 ≤ chartRate B L := by
  have hx := extension_nonneg hb
  unfold chartRate
  positivity

theorem ray_lipschitz (hn : closeTwo n e) (hf : flatHalf n)
    (hb : 1 ≤ B) (he : e ≤ admissibleSize B)
    (hl : LipschitzOnWith L (fun z => (start z,finish z)) valid)
    (i : Sheet) (z x w y : Pair) (hz : rayRelation B n i z x) (hw : rayRelation B n i w y) :
    dist x y ≤ chartRate B L * dist z w := by
  obtain ⟨hx,hz',g,p,hg₀,hg₁,hg₂,hg₃⟩ := hz
  obtain ⟨hy,hw',g',p',hh₀,hh₁,hh₂,hh₃⟩ := hw
  obtain ⟨h₁,_,h₂⟩ := admissibleSize_le hb he
  have hh := stable_passages g g' hn h₁ hf hb h₂ p p'
  have hd : endError p.middle p'.middle ≤ 2*(L:ℝ)*dist z w := by
    have hj := hl.dist_le_mul _ hz' _ hw'
    rw [Prod.dist_eq] at hj
    rw [endError,diffX,diffX,Passage.middle,Passage.middle,
      Ray.reparam_first,Ray.reparam_first,Ray.reparam_last,Ray.reparam_last,
      ← hg₂,← hg₃,← hh₂,← hh₃,← dist_eq_norm,← dist_eq_norm,two_mul,add_mul]
    exact add_le_add ((le_max_left _ _).trans hj) ((le_max_right _ _).trans hj)
  have hr := mul_le_mul_of_nonneg_left hd (extension_nonneg hb)
  have ho := outer_inverse hb hx.1 hy.1
  have ht := outer_inverse hb hx.2 hy.2
  rw [← hg₀,← hh₀] at ho
  rw [← hg₁,← hh₁] at ht
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,chartRate,mul_assoc (Real.pi/2),
    mul_assoc (extensionCost _ _)]
  exact max_le (ho.trans (mul_le_mul_of_nonneg_left (hh.1.trans hr) (by positivity)))
    (ht.trans (mul_le_mul_of_nonneg_left (hh.2.trans hr) (by positivity)))

#print axioms admissibleSize_pos
#print axioms admissibleSize_le
#print axioms intercept_affine
#print axioms intercept_bound
#print axioms passage_offset
#print axioms passage_chord
#print axioms extension_nonneg
#print axioms chart_nonneg
#print axioms ray_lipschitz
end Helmholtz.Concentration.P1S5Geometry
end
