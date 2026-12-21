import NextB2Young
import Helmholtz.P1S5GraphTwo

/-! Both strong Schur endpoints on L¹∩L². We retain the constants,
since merely knowing that the second moment is finite for every
contrast would not justify interpolation uniformly in the metric. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel Helmholtz.P1S5Polar
open Helmholtz.P1S5Gain (Repeated repeatedWave double_bound)
open MeasureTheory Filter FourierTransform
open scoped Real Topology
set_option maxHeartbeats 1800000

variable {A : P1S5Kernel.Matrix} {C R B : ℝ} {v f : Contrast}

theorem repeated_budget (hf : Integrable (⇑f) volume)
    (hd : Repeated f B) (hb : 0 ≤ B) (j : Fin 2) :
    Square (fun ξ => ‖repeatedWave f j ξ‖) B := by
  let t := fun n : ℕ => 1 / ((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht' (n : ℕ) : t n ≤ 1 := div_le_self zero_le_one (by simp)
  have hl : Tendsto t atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (ht n).ne'⟩
  choose g h hg hh hsmall he he' using fun n => hd j (t n) (ht n) (ht' n)
  have hm : Continuous (factor j) := by unfold factor;fun_prop
  have ha : Measurable (repeatedWave f j) :=
    (hm.measurable.pow_const 2).mul (Lp.stronglyMeasurable (freq f)).measurable
  have hh' : ∀ᵐ ξ ∂volume, Tendsto (fun n => freq (h n) ξ) atTop (𝓝 (repeatedWave f j ξ)) := by
    filter_upwards [lift_fourier hf,ae_all_iff.mpr (fun n => lift_fourier (hh n))]
      with ξ hξ hx
    refine (((phase_limit j ξ).comp hl |>.pow 2).mul_const (freq f ξ)).congr ?_
    intro n
    change slope (phase j ξ) 0 (t n)^2 * freq f ξ = _
    rw [hξ,hx n,diff_fourier (hg n) (he' n),diff_fourier hf (he n),pow_two,mul_assoc]
  obtain ⟨hi,hs⟩ := fatou_l2 (g:=fun n => freq (h n)) ha
    (fun n => (freq_norm _).trans_le (hsmall n)) hh'
  exact ⟨fun _ => norm_nonneg _,ha.norm,hi,hb,hs⟩

theorem freq_budget (v : Contrast) : Square (fun ξ => ‖freq v ξ‖) ‖v‖ :=
  ⟨fun _ => norm_nonneg _,(Lp.stronglyMeasurable _).measurable.norm,
    (Lp.memLp (freq v)).norm.integrable_sq,norm_nonneg _,by rw [← energy,freq_norm]⟩

def graph (k : ℕ) (v : Contrast) (ξ : Plane) := (weight ξ)^k * ‖freq v ξ‖

theorem graph_meas (k : ℕ) (v : Contrast) : Measurable (graph k v) :=
  (weight_continuous.measurable.pow_const k).mul (Lp.stronglyMeasurable _).measurable.norm

theorem graph_nonneg (k : ℕ) (v : Contrast) (ξ : Plane) : 0 ≤ graph k v ξ :=
  mul_nonneg (pow_nonneg (weightE_pos ξ).le _) (norm_nonneg _)

theorem graph_two (hf : Integrable (⇑f) volume) (hd : Repeated f B) (hb : ‖f‖ ≤ B) :
    Square (graph 2 f) (3*B) := by
  have hr := repeated_budget hf hd ((norm_nonneg _).trans hb)
  have h := (((freq_budget f).enlarge hb).add (hr 0)).add (hr 1)
  rw [show B+B+B=3*B by ring] at h
  refine h.transfer (graph_nonneg _ _) (graph_meas _ _) ?_
  filter_upwards with ξ
  have hn (j : Fin 2) : ‖repeatedWave f j ξ‖ = (2*π*ξ j)^2 * ‖freq f ξ‖ := by
    rw [repeatedWave,norm_mul,norm_pow,factor,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply le_of_eq
  rw [graph,weight,Real.sq_sqrt (by positivity),mul_pow _ ‖ξ‖,← plane_square,hn,hn]
  ring

theorem strong_two (ha : Regular C R A) (he : Estimates C (Function.uncurry A))
    (hv : Integrable (⇑v) volume) :
    Square (graph 2 (ha.bound.act v)) (3*(M (cover C R)*‖v‖)) := by
  refine graph_two (ha.bound.l1 hv) ?_ (ha.bound.small v)
  intro j t ht ht'
  have h₁ := ha.first j t ht ht'
  have h₂ := double_bound ha he j ht ht'
  exact ⟨h₁.act v,h₂.act v,h₁.l1 hv,h₂.l1 hv,h₂.small v,
    ha.bound.translation h₁ v,h₁.translation h₂ v⟩

theorem strong_one (ha : Regular C R A) (hv : Integrable (⇑v) volume) :
    Square (graph 1 (ha.bound.act v)) (4*(M (cover C R)*‖down v‖)) := by
  have hd : Difference (ha.bound.act v) (2*M (cover C R) * ‖down v‖) := by
    intro j t ht ht'
    have h := ha.first j t ht ht'
    exact ⟨h.act v,h.l1 hv,h.hminus (ha.cross j ht ht') hv,ha.bound.translation h v⟩
  obtain ⟨g,hg,hb⟩ := derivative_graph (ha.bound.l1 hv) (ha.bound.hminus ha.second hv) hd
  have h : Square (fun ξ => ‖g ξ‖) ‖g‖ :=
    ⟨fun _ => norm_nonneg _,(Lp.stronglyMeasurable g).measurable.norm,
      (Lp.memLp g).norm.integrable_sq,norm_nonneg _,(energy _).symm.le⟩
  refine (h.enlarge (hb.trans_eq (by ring : 2*(2*M (cover C R)*‖down v‖) =
      4*(M (cover C R)*‖down v‖)))).transfer (graph_nonneg _ _) (graph_meas _ _) ?_
  filter_upwards [hg] with ξ hx
  rw [graph,pow_one,hx,norm_smul,Real.norm_of_nonneg (weightE_pos ξ).le]

theorem act_sub {D : Majorant} (ha : Bound D A) (v u : Contrast) :
    ha.act (v-u) = ha.act v-ha.act u := by
  apply Lp.ext
  filter_upwards [ha.ae (v-u),ha.ae v,ha.ae u,ha.row v,ha.row u,
    Lp.coeFn_sub (ha.act v) (ha.act u)] with x h₁ h₂ h₃ hi hj he
  rw [he,Pi.sub_apply,h₁,h₂,h₃,raw,raw,raw,← integral_sub hi.1 hj.1]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v u] with y hy
  rw [hy,Pi.sub_apply,mul_sub]

end Helmholtz.Simple.Upper.HalfOrder
end
