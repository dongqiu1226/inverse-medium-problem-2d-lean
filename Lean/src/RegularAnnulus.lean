import CenterPatch

/-!
Appendix A, punctured regular foliation. On each fixed compact
annulus use only pointwise transversality and continuity of the
second derivative. An implicit choice of a uniformly bounded normal
velocity up to extinction is not needed.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

structure Layer (m f : Fn) (x : Plane) : Prop where
  twice : TwiceAt f x
  continuous2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x
  regular : fderiv ℝ f x ≠ 0
  tangent : ∀ y, fderiv ℝ f x y = 0 → m x*‖y‖^2 ≤ metricHessian m f x y

variable {m f : Fn} {x : Plane} {C : ℝ}

theorem from_arrival {R t : ℝ} {P : ℝ → ℝ} {X p : Family} {F V U : ℝ → Plane}
    (hm : Coefficient m C) (h : Arrival f P X t) (a : Motion m R P X p t F V U)
    (s : ℝ) (hf : ∀ᶠ z in 𝓝 (X t s), DifferentiableAt ℝ f z)
    (hd : ContinuousAt (fderiv ℝ (fderiv ℝ f)) (X t s)) :
    Layer m f (X t s) := by
  refine ⟨⟨hf,(h.2.2 s).2⟩,hd,?_,fun y hy => (h.tangent_metric a hm s y hy).symm.le⟩
  intro hz
  have he := h.material a s
  rw [hz,ContinuousLinearMap.zero_apply] at he
  norm_num at he

theorem normalize_covector {L : Covector} {r : ℝ} (hr : 0 < r) (hl : r ≤ ‖L‖) :
    ∃ v : Plane, L v = -1 ∧ ‖v‖ ≤ 2/r := by
  have he : ∃ y, r/2*‖y‖ < ‖L y‖ := by
    by_contra! h
    linarith [L.opNorm_le_bound (by positivity : 0 ≤ r/2) h]
  obtain ⟨y,hy⟩ := he
  have hp := lt_of_le_of_lt (by positivity : 0 ≤ r/2*‖y‖) hy
  have hn : L y ≠ 0 := norm_pos_iff.mp hp
  refine ⟨(-(L y)⁻¹) • y,?_,?_⟩
  · rw [map_smul,smul_eq_mul,neg_mul,inv_mul_cancel₀ hn]
  · rw [norm_smul,norm_neg,norm_inv,inv_mul_eq_div,div_le_div_iff₀ hp hr]
    linarith

theorem compact_bounds {S : Set Plane} (hs : IsCompact S) (hne : S.Nonempty)
    (hf : ∀ z ∈ S, Layer m f z) :
    ∃ G D B : ℝ, 0 ≤ G ∧ 0 ≤ D ∧ 0 < B ∧ ∀ z ∈ S,
      ‖fderiv ℝ f z‖ ≤ G ∧ ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ D ∧
      ∃ v : Plane, fderiv ℝ f z v = -1 ∧ ‖v‖ ≤ B := by
  have hg : ContinuousOn (fun z => ‖fderiv ℝ f z‖) S :=
    fun z hz => (hf z hz).twice.second.continuousAt.norm.continuousWithinAt
  have hd : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ f) z‖) S :=
    by
      have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ f)) S :=
        fun z hz => (hf z hz).continuous2.continuousWithinAt
      apply ContinuousOn.norm (f := fderiv ℝ (fderiv ℝ f))
      exact hcont
  obtain ⟨p,hp,h₀⟩ := hs.exists_isMinOn hne hg
  obtain ⟨q,_,h₁⟩ := hs.exists_isMaxOn hne hg
  obtain ⟨y,_,h₂⟩ := hs.exists_isMaxOn hne hd
  have hl := norm_pos_iff.mpr (hf p hp).regular
  refine ⟨‖fderiv ℝ f q‖,‖fderiv ℝ (fderiv ℝ f) y‖,2/‖fderiv ℝ f p‖,
    norm_nonneg _,norm_nonneg (fderiv ℝ (fderiv ℝ f) y),by positivity,?_⟩
  intro z hz
  exact ⟨h₁ hz,h₂ hz,normalize_covector hl (h₀ hz)⟩

theorem TwiceAt.exp (h : TwiceAt f x) (A : ℝ) : TwiceAt (exponential A f) x := by
  let J := fun z => (A*Real.exp (A*f z)) • fderiv ℝ f z
  have he : fderiv ℝ (exponential A f) =ᶠ[𝓝 x] J :=
    h.near.mono (fun _ hy => exponential_first A hy)
  have hj : DifferentiableAt ℝ J x := (((h.first.const_mul A).exp).const_mul A).smul h.second
  exact ⟨h.near.mono (fun _ hy => (hy.const_mul A).exp),hj.congr_of_eventuallyEq he⟩

theorem convex_annulus {S : Set Plane} (hs : IsCompact S) (hne : S.Nonempty)
    (hm : Coefficient m C) (hf : ∀ z ∈ S, Layer m f z) {l : ℝ}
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
    convex_correction hμ hJ hv₀ hv₁ ht (form_cost hm hu hv) y
  rw [exponential_metric A m h.twice.near h.twice.second, mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hl z hz) hA.le)) hA.le)
    hq (by positivity) (by positivity)

def outer (S : Set Plane) (p : Plane) (r : ℝ) := S ∩ {x | r ≤ ‖x-p‖}

theorem outer_compact {S : Set Plane} (hs : IsCompact S) (p : Plane) (r : ℝ) :
    IsCompact (outer S p r) :=
  hs.inter_right (isClosed_le continuous_const (norm_sub_cont p))

theorem separated_layers {S : Set Plane} (hs : IsCompact S) (p : Plane)
    {R : ℝ} (hR : 0 < R) (hne : (outer S p R).Nonempty)
    (hf : ∀ x ∈ S, ContinuousAt f x) (hp : ContinuousAt f p)
    (hmin : ∀ x ∈ S, x ≠ p → f p < f x) :
    ∃ l H r : ℝ, 0 < r ∧ r < R ∧ l < H ∧
      (∀ x ∈ S, ‖x-p‖ = r → f x ≤ l) ∧ (∀ x ∈ S, ‖x-p‖ = R → H ≤ f x) := by
  have h₀ : ContinuousOn f (outer S p R) :=
    fun x hx => (hf x hx.1).continuousWithinAt
  obtain ⟨q,hq,hq'⟩ := (outer_compact hs p R).exists_isMinOn hne h₀
  have hq₀ : q ≠ p := by
    intro he
    have hr : R ≤ ‖q-p‖ := hq.2
    rw [he,sub_self,norm_zero] at hr
    exact (not_le.mpr hR) hr
  have hi := hmin q hq.1 hq₀
  let l := (f p + f q)/2
  have hl : f p < l := by unfold l; linarith
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp (hp (Iio_mem_nhds hl))
  let r := min (a/2) (R/2)
  have hr : r < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hr' : r < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨l,f q,r,lt_min (by positivity) (by positivity),hr,by unfold l; linarith,?_,?_⟩
  · intro z _ hz
    have hu : z ∈ Metric.ball p a := by rw [Metric.mem_ball,dist_eq_norm,hz]; exact hr'
    exact (show f z < l from hb hu).le
  · intro z hz he
    exact hq' (show z ∈ outer S p R from ⟨hz,he.ge⟩)

#print axioms from_arrival
#print axioms normalize_covector
#print axioms compact_bounds
#print axioms TwiceAt.exp
#print axioms convex_annulus
#print axioms outer_compact
#print axioms separated_layers

end Helmholtz.Concentration.Shortening.Rounding
end
