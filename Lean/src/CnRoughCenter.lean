import CnRoughJet

/-!
Appendix A, lines 2819–2828. Choose the inner Euclidean barrier before taking annular extrema. Apply the prior normalized exponential and rounded maximum at the rough-metric level.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace


variable {m f : Fn} {S : Set Plane} {p : Plane} {C r R δ : ℝ}

theorem rough_annulus {S : Set Plane} (hs : IsCompact S) (hne : S.Nonempty)
    (hm : Bounds m C) (hf : ∀ z ∈ S, Layer m f z) {l : ℝ}
    (hl : ∀ z ∈ S, l ≤ f z) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ z ∈ S, Positive m (exponential A f) δ z := by
  obtain ⟨G,D,B,hG,hD,hB,hb⟩ := compact_bounds hs hne hf
  let J := jetCost C G D
  let μ := 1/C
  let A := gain μ J B
  have hc := hm.cp
  have hμ : 0 < μ := by unfold μ; positivity
  have hJ : 0 ≤ J := by unfold J jetCost; positivity
  have hA : 0 < A := gain_pos hμ hJ
  refine ⟨A,A*Real.exp (A*l)*(μ/4),hA,by positivity,?_⟩
  intro z hz
  have h := hf z hz
  obtain ⟨hu,hv,v,hv₀,hv₁⟩ := hb z hz
  refine ⟨h.twice.exp A,?_⟩
  intro y
  have ht (w : Plane) (hw : fderiv ℝ f z w = 0) :
      μ*‖w‖^2 ≤ metricHessian m f z w := by
    refine le_trans ?_ (h.tangent w hw)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [show μ = 1/C by rfl, div_le_iff₀ hc,mul_comm]
    exact (div_le_iff₀ (hm.pos _)).mp (hm.inv _)
  have hq : μ/4*‖y‖^2 ≤ metricHessian m f z y + A*(fderiv ℝ f z y)^2 :=
    convex_correction hμ hJ hv₀ hv₁ ht (rough_form_cost hm hu hv) y
  rw [exponential_metric A m h.twice.near h.twice.second, mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hl z hz) hA.le)) hA.le)
    hq (by positivity) (by positivity)

theorem rough_center {C l H : ℝ} (hm : Bounds m C)
    (hp : 0 < r) (hr : r < R) (hu : R ≤ centerRadius C)
    (hd : 0 < δ) (hl : l < H) (S : Set Plane)
    (hf : ∀ x ∈ S, r ≤ ‖x-p‖ → Positive m f δ x)
    (hi : ∀ x ∈ S, ‖x-p‖ = r → f x ≤ l)
    (ho : ∀ x ∈ S, ‖x-p‖ = R → H ≤ f x) :
    ∃ δ' : ℝ, 0 < δ' ∧
      (∀ x ∈ S, Positive m (insertCenter f p r R l H) δ' x) ∧
      ∀ x : Plane, R < ‖x-p‖ →
        insertCenter f p r R l H x = f x + margin l H*shift := by
  have hR := hp.trans hr
  have ha : 0 < amplitude R l H := div_pos (sub_pos.mpr hl) (by positivity)
  have hε : 0 < margin l H := div_pos (sub_pos.mpr hl) (by norm_num)
  refine ⟨min δ (amplitude R l H),lt_min hd ha,?_,?_⟩
  · intro x hx
    refine patch_positive hε hr (fun h ↦ (hf x hx h).lower (min_le_left _ _))
      (fun h ↦ (rough_bowl_positive hm ha p _ (h.trans hu)).lower (min_le_right _ _)) ?_ ?_
    · intro hi'
      rw [bowl,floorValue,margin]
      linarith [hi x hx hi',mul_nonneg ha.le (sq_nonneg ‖x-p‖)]
    · intro ho'
      have hv : amplitude R l H*R^2 = (H-l)/3 := by unfold amplitude; field_simp
      rw [bowl,ho',hv,floorValue,margin]
      linarith [ho x hx ho']
  · intro x hx
    rw [insertCenter,patch,if_neg (not_lt.mpr (hr.trans hx).le),if_pos hx,offset]

theorem rough_fill (hm : Bounds m C) (hs : IsCompact S)
    (hp : p ∈ S) (hne : ∃ z ∈ S, z ≠ p)
    (hc : ContinuousAt f p) (hmin : ∀ x ∈ S, x ≠ p → f p < f x)
    (hreg : ∀ x ∈ S, x ≠ p → Layer m f x) :
    ∃ (F : Fn) (δ A R b : ℝ), 0 < δ ∧ 0 < A ∧ 0 < R ∧
      (∀ x ∈ S, Positive m F δ x) ∧
      ∀ x : Plane, R < ‖x-p‖ → F x = Real.exp (A*f x) + b := by
  obtain ⟨z,hz,hn⟩ := hne
  have h₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let R := min (centerRadius C) ‖z-p‖
  have hR : 0 < R := lt_min (centerRadius_pos hm.cp) h₁
  have hR' : R ≤ centerRadius C := min_le_left _ _
  have h₀ : (outer S p R).Nonempty := ⟨z,hz,show R ≤ ‖z-p‖ from min_le_right _ _⟩
  have hf (x) (hx : x ∈ S) : ContinuousAt f x := by
    by_cases he : x = p
    · exact he.symm ▸ hc
    · exact (hreg x hx he).twice.first.continuousAt
  obtain ⟨l,H,r,hr,hrR,hl,hi,ho⟩ := separated_layers hs p hR h₀ hf hc hmin
  have hne' : (outer S p r).Nonempty := ⟨z,hz,hrR.le.trans (min_le_right _ _)⟩
  have hex (x) (hx : x ∈ outer S p r) : x ≠ p :=
    sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le hx.2))
  have hg (x) (hx : x ∈ outer S p r) := hreg x hx.1 (hex x hx)
  have hmi (x) (hx : x ∈ outer S p r) := (hmin x hx.1 (hex x hx)).le
  obtain ⟨A,δ,hA,hδ,hf'⟩ := rough_annulus (outer_compact hs p r) hne' hm hg hmi
  have hL := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hl hA)
  have hl' (x) (hx : x ∈ S) (h : ‖x-p‖ = r) :
      exponential A f x ≤ Real.exp (A*l) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi x hx h) hA.le)
  have hH' (x) (hx : x ∈ S) (h : ‖x-p‖ = R) :
      Real.exp (A*H) ≤ exponential A f x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ho x hx h) hA.le)
  obtain ⟨δ',hδ',hd,he⟩ := rough_center hm hr hrR hR' hδ hL S
    (fun x hx hrx ↦ hf' x ⟨hx,hrx⟩) hl' hH'
  exact ⟨_,δ',A,R,margin (Real.exp (A*l)) (Real.exp (A*H))*shift,
    hδ',hA,hR,hd,he⟩


#print axioms rough_annulus
#print axioms rough_center
#print axioms rough_fill

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
