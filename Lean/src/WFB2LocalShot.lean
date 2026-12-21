import WFB2ShootingTube

/-! Parameter-dependent inverse theorem for velocity shooting. The
medium parameter is only topological. Differentiability and local
inversion are only taken in the two-dimensional velocity variable. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Set Metric Filter
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1400000
variable {A : Type*} [TopologicalSpace A]
variable {F : A → Plane → Plane → Plane} {q : Endpoints A} {v : Plane}

theorem half_contraction {G : Plane → Plane} {r : ℝ} (hr : 0 < r)
    (hc : dist (G v) v ≤ r / 2)
    (hd : ∀ w ∈ closedBall v r, DifferentiableAt ℝ G w ∧ ‖fderiv ℝ G w‖ ≤ 1/2) :
    ∃ u ∈ closedBall v r, G u = u ∧ ∀ w ∈ closedBall v r, G w = w → w = u := by
  let B := closedBall v r
  have hl (w : Plane) (hw : w ∈ B) (u : Plane) (hu : u ∈ B) :
      dist (G w) (G u) ≤ (1/2:ℝ) * dist w u := by
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall v r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) hu hw
  have hv : v ∈ B := mem_closedBall_self hr.le
  have hG : MapsTo G B B := by
    intro w hw
    have h₁ := hl w hw v hv
    change dist w v ≤ r at hw
    change dist (G w) v ≤ r
    linarith [dist_triangle (G w) (G v) v]
  let g := hG.restrict G B B
  letI : Nonempty B := ⟨⟨v,hv⟩⟩
  letI : CompleteSpace B := isClosed_closedBall.completeSpace_coe
  have hg : ContractingWith ⟨1/2,by norm_num⟩ g := by
    refine ⟨by change (1/2:ℝ) < 1; norm_num,?_⟩
    exact LipschitzWith.of_dist_le_mul fun w u => hl _ w.2 _ u.2
  let u := ContractingWith.fixedPoint g hg
  have hu : G u = u := congrArg Subtype.val (show g u = u from hg.fixedPoint_isFixedPt)
  refine ⟨u,u.2,hu,?_⟩
  intro w hw he
  have h := hl w hw u u.2
  rw [he,hu] at h
  exact dist_le_zero.mp (by linarith)

abbrev VelocityMap := Plane →L[ℝ] Plane

def residualLinear (L D : VelocityMap) : VelocityMap :=
  ContinuousLinearMap.id ℝ Plane - L.comp D

theorem invertible_from_half {L D : VelocityMap} (h : ‖residualLinear L D‖ ≤ 1/2) :
    Function.Bijective D := by
  have hi : Function.Injective D.toLinearMap := by
    intro x y he
    change D x = D y at he
    have he' : residualLinear L D (x-y) = x-y := by
      simp [residualLinear,map_sub,he]
    have hh := (residualLinear L D).le_opNorm (x-y)
    rw [he'] at hh
    have hs := hh.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=D.toLinearMap) rfl).mp hi⟩

theorem local_shot_of_derivative
    (hc : Continuous (fun p : Endpoints A × Plane => F p.1.1 p.1.2.1 p.2))
    (hd : ∀ a x, Differentiable ℝ (F a x))
    (hj : Continuous (fun p : Endpoints A × Plane => fderiv ℝ (F p.1.1 p.1.2.1) p.2))
    (hs : Shot F q v) (hu : RegularShot F q v) : LocalShot F q v := by
  let D := fun p : Endpoints A × Plane => fderiv ℝ (F p.1.1 p.1.2.1) p.2
  let e := (LinearEquiv.ofBijective (D (q,v)).toLinearMap hu.2).toContinuousLinearEquiv
  let L : VelocityMap := e.symm.toContinuousLinearMap
  have h₀ : residualLinear L (D (q,v)) = 0 := by
    ext1 w
    change w - e.symm (e w) = 0
    rw [e.symm_apply_apply,sub_self]
  have hJ : Continuous (fun p => residualLinear L (D p)) :=
    continuous_const.sub ((continuous_const (y:=L)).clm_comp hj)
  have hnear : ∀ᶠ p in 𝓝 (q,v), ‖residualLinear L (D p)‖ < 1/2 :=
    hJ.norm.continuousAt.eventually (gt_mem_nhds (by
      change ‖residualLinear L (D (q,v))‖ < 1/2
      rw [h₀,norm_zero]
      norm_num))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  let G := fun (p : Endpoints A) (w : Plane) => w - L (F p.1 p.2.1 w - p.2.2)
  have hG : Continuous (fun p => G p v) := continuous_const.sub (L.continuous.comp
    ((hc.comp (continuous_id.prodMk continuous_const)).sub continuous_snd.snd))
  have hfix (p : Endpoints A) (w : Plane) : G p w = w ↔ Shot F p w := by
    change w - e.symm (F p.1 p.2.1 w - p.2.2) = w ↔ F p.1 p.2.1 w = p.2.2
    rw [sub_eq_self,map_eq_zero_iff _ e.symm.injective,sub_eq_zero]
  have hsmall : ∀ᶠ p in 𝓝 q, dist (G p v) v < r/2 :=
    (hG.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds (by
        change dist (G q v) v < r/2
        rw [(hfix q v).mpr hs,dist_self]
        exact half_pos hr))
  refine ⟨ball v r,isOpen_ball,mem_ball_self hr,?_⟩
  filter_upwards [hU,hsmall] with p hp hp'
  have hD (w : Plane) : HasFDerivAt (G p) (residualLinear L (D (p,w))) w :=
    (hasFDerivAt_id w).sub (L.hasFDerivAt.comp w ((hd p.1 p.2.1 w).hasFDerivAt.sub_const p.2.2))
  have hbound (w : Plane) (hw : w ∈ closedBall v r) : ‖residualLinear L (D (p,w))‖ ≤ 1/2 :=
    le_of_lt (hUV (show (p,w) ∈ U ×ˢ V from ⟨hp,hr' hw⟩))
  obtain ⟨u,hu',he,huniq⟩ := half_contraction (G:=G p) hr hp'.le (fun w hw =>
    ⟨(hD w).differentiableAt,by rw [(hD w).fderiv]; exact hbound w hw⟩)
  exact ⟨u,(hfix p u).mp he,⟨hd _ _ _,invertible_from_half (hbound u hu')⟩,
    fun w hw hw' => huniq w (ball_subset_closedBall hw) ((hfix p w).mpr hw')⟩

#print axioms half_contraction
#print axioms invertible_from_half
#print axioms local_shot_of_derivative
end Helmholtz.Interfaces.RayForms
end
