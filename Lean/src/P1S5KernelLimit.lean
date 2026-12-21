import Helmholtz.P1RayDensity
import RayMultipliers
import Helmholtz.P1S5Bounded
import Helmholtz.P1S5ScaleRecover

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
The regular remainder is controlled in the entire order-one graph.
A sequence converging in H⁻¹ thus gives a genuine H¹ limit for this
term, before any L² regularity of the input has been established.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S5Kernel
open Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.P1Positive
open MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1200000

variable {D : Plane → ℝ} {A : Matrix} {C R : ℝ} {v w : Contrast} {g h : State}

theorem act_sub (ha : Bound D A) (v w : Contrast) : ha.act (v-w) = ha.act v - ha.act w := by
  apply Lp.ext
  filter_upwards [ha.ae (v-w),ha.ae v,ha.ae w,ha.row v,ha.row w,
    Lp.coeFn_sub (ha.act v) (ha.act w)] with x hs hv hw hi hj he
  rw [hs,he,Pi.sub_apply,hv,hw,raw,raw,raw,← integral_sub hi.1 hj.1]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v w] with y hy
  rw [hy,Pi.sub_apply,mul_sub]

theorem graph_low (hg : HOneCoordinate v g) : low.op g = freq v := by
  apply Lp.ext
  filter_upwards [hg,low.op_ae g] with ξ hξ he
  rw [he,hξ]
  exact inv_smul_smul₀ (zero_lt_one.trans_le (weight_one ξ)).ne' _

theorem graph_sub (hg : HOneCoordinate v g) (hh : HOneCoordinate w h) :
    HOneCoordinate (v-w) (g-h) := by
  filter_upwards [hg,hh,Lp.coeFn_sub g h,Lp.coeFn_sub (freq v) (freq w)] with ξ hn hm he hf
  rw [he,Pi.sub_apply,hn,hm,freq_minus,hf,Pi.sub_apply,smul_sub]

theorem graph_estimate (ha : Regular C R A) (hv : Supported v) :
    ∃ g : State, HOneCoordinate (ha.bound.act v) g ∧
      ‖g‖ ≤ 4*M (cover C R)*‖down v‖ := by
  obtain ⟨_,hh,hi,_⟩ := supported_representative hv
  have hv' : Integrable (⇑v) volume := hi.congr hh.symm
  have h₁ := ha.bound.hminus ha.second hv'
  have h₂ : Difference (ha.bound.act v) (2*M (cover C R)*‖down v‖) := by
    intro j t ht ht'
    have hd := ha.first j t ht ht'
    exact ⟨hd.act v,hd.l1 hv',hd.hminus (ha.cross j ht ht') hv',ha.bound.translation hd v⟩
  obtain ⟨g,hg,hg'⟩ := derivative_graph (ha.bound.l1 hv') h₁ h₂
  exact ⟨g,hg,hg'.trans_eq (by ring)⟩

theorem graph_cauchy (ha : Regular C R A) {x : ℕ → Contrast} {y : ℕ → State}
    (hx : ∀ i, Supported (x i)) (hy : ∀ i, HOneCoordinate (ha.bound.act (x i)) (y i))
    (hc : CauchySeq (fun i => down (x i))) : CauchySeq y := by
  have hp := ha.bound.mass
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc (ε / (4*M (cover C R))) (by positivity)
  refine ⟨N,?_⟩
  intro i hi j hj
  obtain ⟨g,hg,hg'⟩ := graph_estimate ha (supported_sub (hx i) (hx j))
  have he : y i - y j = g := by
    apply low_injective
    rw [graph_low (graph_sub (hy i) (hy j)),graph_low hg,act_sub]
  rw [dist_eq_norm,he]
  refine hg'.trans_lt ?_
  rw [down_sub,mul_comm,← dist_eq_norm]
  exact (lt_div_iff₀ (by positivity)).mp (hN i hi j hj)

theorem low_power (g : State) : Integrable (power 2 (low.op g)) := by
  have hm := (Lp.stronglyMeasurable (low.op g)).measurable
  refine ((Lp.memLp g).norm.integrable_sq).mono' (by unfold power; fun_prop) ?_
  filter_upwards [low.op_ae g] with ξ hξ
  have hp : 0 < weight ξ := zero_lt_one.trans_le (weight_one _)
  change ‖‖ξ‖^2 * ‖low.op g ξ‖^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),hξ,norm_smul,mul_pow,← mul_assoc]
  change ‖ξ‖^2 * ‖(weight ξ)⁻¹‖^2 * ‖g ξ‖^2 ≤ _
  rw [Real.norm_eq_abs,sq_abs,← mul_pow,← div_eq_mul_inv]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (by positivity) ((div_le_one hp).mpr (weight_large _)))

theorem kernel_limit (ha : Regular C R A) {x : ℕ → Contrast}
    (hx : ∀ i, Supported (x i)) (hc : CauchySeq (fun i => down (x i))) :
    ∃ F : State, Integrable (power 2 F) ∧
      Tendsto (fun i => freq (ha.bound.act (x i))) atTop (𝓝 F) := by
  choose y hy _ using fun i => graph_estimate ha (hx i)
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete (graph_cauchy ha hx hy hc)
  exact ⟨low.op g,low_power g,((low.op.continuous.tendsto g).comp hg).congr
    (fun i => graph_low (hy i))⟩

#print axioms act_sub
#print axioms graph_low
#print axioms graph_sub
#print axioms graph_estimate
#print axioms graph_cauchy
#print axioms low_power
#print axioms kernel_limit
end Helmholtz.P1S5Gain
end
