import P1S5JoinPath
import P1S5OuterCross
import P1S5PhysicalPair
import Helmholtz.P1OutsideCost
import Helmholtz.P1WindowTransfer

/-!
Class C. Lemma 5.9, source/main.tex 3226–3231.
Compare actual disk distances by inserting a C¹ competitor in
the interior. Time changes with zero derivative at the junction
keep the joined curve admissible. No minimizing inner ray is selected.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.P1S5Flow
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000

open Helmholtz.P1S5Join
open Helmholtz.P1ChordArea (Pair valid start finish innerAt innerDistance)
variable {B e : ℝ} {u v : Helmholtz.Data.Medium} {x y z w : Plane}
    {J : ℕ} {μ : MetricJet}

theorem inner_distance (hu : innerAgreement J μ u) (x y : Plane) :
    distance (1/3) x y u.n = diskDistance μ J x y 1 := by
  rw [← distance_disk]
  have he {γ : Arc} (hc : Admissible (1/3) x y γ) :
      length u.n γ = length (fun a => metricValue μ J a 1) γ := by
    unfold length
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s hs
    dsimp only
    rw [hu _ (hc.2.2.2 hs)]
  unfold distance
  congr 1
  ext L
  constructor
  · rintro ⟨γ,hγ,rfl⟩
    exact ⟨γ,hγ,he hγ⟩
  rintro ⟨γ,hγ,rfl⟩
  exact ⟨γ,hγ,(he hγ).symm⟩

theorem inner_chord (hu : innerAgreement J μ u) {p : Pair} (hp : p ∈ valid)
    (hx : start p = x) (hy : finish p = y) :
    innerAt J μ p = distance (1/3) x y u.n := by
  rw [innerAt,if_pos hp,innerDistance,hx,hy,inner_distance hu]

theorem distance_insert (hb : 1 ≤ B) {a b g : Arc}
    (ha : Admissible B x y a) (hc : Admissible B z w b)
    (hg : Admissible (1/3) y z g) (u : Helmholtz.Data.Medium) :
    distance B x w u.n ≤ length u.n a + distance (1/3) y z u.n + length u.n b := by
  rw [← sub_le_iff_le_add,add_comm (length u.n a),← sub_le_iff_le_add]
  unfold distance
  refine le_csInf ?_ ?_
  · exact ⟨length u.n g,g,hg,rfl⟩
  rintro L ⟨γ,hγ,rfl⟩
  have hγ' : Admissible B y z γ :=
    ⟨hγ.1,hγ.2.1,hγ.2.2.1,fun s hs =>
      closedBall_subset_closedBall (by linarith : (1:ℝ)/3 ≤ B) (hγ.2.2.2 hs)⟩
  have h := competitor (join_path (join_path ha hγ') hc) u.n
  rw [join_length (join_path ha hγ') hc u.cont.continuousOn,
    join_length ha hγ' u.cont.continuousOn] at h
  unfold distance at h
  linarith only [h]

abbrev OuterArc (B : ℝ) := Helmholtz.P1ChordArea.Arc B

theorem arc_cost {T : ℝ} (a : OuterArc T) (u : Helmholtz.Data.Medium) :
    a.cost u = length u.n a.γ := by
  unfold Helmholtz.P1ChordArea.Arc.cost Helmholtz.Simple.OpticalComparison.length
    Helmholtz.Simple.OpticalComparison.speed length
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro s hs
  dsimp only
  rw [speed_global (a.smooth.differentiable (by norm_num)) hs]

theorem ray_piece (g : Minimizer u.n B)
    (hn : closeTwo u.n e) (he : e ≤ 1/2) (hf : flatHalf u.n) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hz : ‖g.x s‖ ≤ B) (hw : ‖g.x t‖ ≤ B)
    (ho : ∀ r ∈ Icc s t, 1/6 ≤ ‖g.x r‖) :
    ∃ a : OuterArc (8*B), Admissible B (g.x s) (g.x t) a.γ ∧
      a.cost u = (t-s)*g.len := by
  let r := g.toRay.reparam s t
  have hout (d : ℝ) (hd : d ∈ seg) : 1/6 ≤ ‖r.x d‖ := by
    apply ho (s+(t-s)*d)
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hst) hd.1),
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hst) hd.2]⟩
  have hc : (∫ d in (0:ℝ)..1, ‖deriv r.x d‖) ≤ 8*B := by
    have hb : 0 ≤ B := (norm_nonneg _).trans hz
    apply integral_below (by positivity)
    intro d hd
    rw [abs_of_nonneg (norm_nonneg _),(r.hx d).deriv]
    exact g.speed_reparam hn he hs hst ht d
  refine ⟨⟨r.x,r.regular,hout,hc⟩,?_,?_⟩
  · have h₁ : r.x 0 = g.x s := Ray.reparam_first _ _ _
    have h₂ : r.x 1 = g.x t := Ray.reparam_last _ _ _
    rw [← h₁,← h₂]
    exact r.disk_path hn he hf (by rwa [h₁]) (by rwa [h₂])
  rw [arc_cost]
  exact r.optical_length.trans (by simp only [r,Ray.reparam,abs_of_nonneg (sub_nonneg.mpr hst)])

#print axioms inner_distance
#print axioms inner_chord
#print axioms distance_insert
#print axioms arc_cost
#print axioms ray_piece
end Helmholtz.Concentration.P1S5Geometry
end
