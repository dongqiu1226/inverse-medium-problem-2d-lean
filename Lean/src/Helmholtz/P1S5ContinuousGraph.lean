import Helmholtz.P1S5SmallGraph

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
The parameters need only give continuity of the values of the
averaged test. Dyadic interpolation supplies continuity in H¹.
-/
noncomputable section
namespace Helmholtz.P1S5Window
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel Helmholtz.P1S5Gain MeasureTheory Metric Set
set_option maxHeartbeats 1100000

variable {A : Type*} [MetricSpace A] [CompactSpace A] {F : A → Plane → ℝ} {R L : ℝ}

theorem uniform_tests (hs : ∀ a, Confined R (F a)) (hc : Continuous (Function.uncurry F))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b, dist a b < d → ∀ x, |(F a-F b) x| ≤ δ := by
  have hk := (isCompact_univ (X:=A)).prod (isCompact_closedBall (0:Plane) R)
  obtain ⟨d,hd,h⟩ := uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc.continuousOn) δ hδ
  refine ⟨d,hd,?_⟩
  intro a b hab x
  rcases le_or_gt R ‖x‖ with hx|hx
  · rw [Pi.sub_apply,hs a _ hx,hs b _ hx,sub_zero,abs_zero]
    exact hδ.le
  have hx' : x ∈ closedBall (0:Plane) R := by simpa [mem_closedBall] using hx.le
  have hh := h (a,x) ⟨mem_univ _,hx'⟩ (b,x) ⟨mem_univ _,hx'⟩ (by
      rw [Prod.dist_eq,dist_self]; exact max_lt hab hd)
  rw [Real.dist_eq] at hh
  exact hh.le

theorem graph_diff {u v : Contrast} {g h w : State} (hg : HOneCoordinate u g)
    (hh : HOneCoordinate v h) (hw : HOneCoordinate (u-v) w) : g-h=w := by
  apply Lp.ext
  filter_upwards [hg,hh,hw,Lp.coeFn_sub g h,Lp.coeFn_sub (freq u) (freq v)]
    with ξ ha hb hc hd he
  rw [hd,Pi.sub_apply,ha,hb,hc,freq_minus,he,Pi.sub_apply,smul_sub]

theorem continuous_graph (hR : 0 < R) (hL : 1 ≤ L) (hs : ∀ a, Confined R (F a))
    (hc : Continuous (Function.uncurry F)) (hb : ∀ a, Small (F a) L)
    (hd : ∀ a, Second (F a) L) :
    ∃ N : A → State, Continuous N ∧ ∀ a, ∃ v : Contrast,
      ⇑v =ᵐ[volume] F a ∧ HOneCoordinate v (N a) := by
  obtain ⟨C,hC,hg⟩ := small_graph hR
  have ha (a : A) : Continuous (F a) :=
    hc.comp (continuous_const.prodMk continuous_id)
  choose v hv using fun a => (hs a).lp (ha a)
  choose N hn _ using fun a => hg (F a) (v a) L (hs a) (hv a) (zero_le_one.trans hL) (hb a)
  refine ⟨N,?_,fun a => ⟨v a,hv a,hn a⟩⟩
  apply UniformContinuous.continuous
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hC' : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨δ,hδ,h⟩ := interpolation (by positivity : 0 < ε/(2*C)) (by linarith : 1 ≤ L+L)
  obtain ⟨d,hd',hu⟩ := uniform_tests hs hc hδ
  refine ⟨d,hd',?_⟩
  intro a b hab
  have he : ⇑(v a-v b) =ᵐ[volume] F a-F b := by
    filter_upwards [Lp.coeFn_sub (v a) (v b),hv a,hv b] with x hx hy hz
    rw [hx,Pi.sub_apply,hy,hz,Pi.sub_apply]
  obtain ⟨w,hw,hw'⟩ := hg _ _ _ ((hs a).sub (hs b)) he (by positivity : 0 ≤ ε/(2*C))
    (h _ ((hd a).sub (hd b)) (hu a b hab))
  rw [dist_eq_norm,graph_diff (hn a) (hn b) hw]
  apply hw'.trans_lt
  rw [show C*(ε/(2*C)) = ε/2 by field_simp]
  linarith

#print axioms uniform_tests
#print axioms graph_diff
#print axioms continuous_graph
end Helmholtz.P1S5Window
end
