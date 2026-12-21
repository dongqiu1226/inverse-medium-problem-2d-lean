import HourFStrips

/-! Two fixed directional cutoffs for the total field and a wider
opposite cutoff for the readout. Their symbols reduce exactly to
functions of horizontal momentum on a neighbourhood of the local
characteristic set. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

def posCap : ContDiffBump (0:ℂ) := ⟨3/4,1,by norm_num,by norm_num⟩
def momCap : ContDiffBump (0:ℂ) := ⟨3/2,2,by norm_num,by norm_num⟩

def gate (δ : ℝ) (rev : Bool) (ξ : ℝ) :=
  Real.smoothTransition ((orient rev * ξ - (1-2*δ))/(δ/4))

def select (δ : ℝ) (rev : Bool) : Slice ℂ :=
  fun x => posCap x.1 * momCap x.2 * gate δ rev x.2.re

variable {δ : ℝ} {r p : ℕ} {h : LensData r p} {x : ℂ × ℂ}

theorem gate_smooth (δ : ℝ) (rev : Bool) : ContDiff ℝ ∞ (gate δ rev) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)

theorem select_smooth (hd : 0 < δ) (rev : Bool) : ContDiff ℝ ∞ (select δ rev) :=
  ((posCap.contDiff.comp contDiff_fst).mul (momCap.contDiff.comp contDiff_snd)).mul
    ((gate_smooth δ rev).comp (Complex.reCLM.contDiff.comp contDiff_snd))

theorem select_compact (δ : ℝ) (rev : Bool) : HasCompactSupport (select δ rev) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:ℂ) 1).prod (isCompact_closedBall (0:ℂ) 2))
  intro x hx
  have hm := mul_ne_zero_iff.mp (show posCap x.1 * momCap x.2 * gate δ rev x.2.re ≠ 0 from hx)
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hm.1
  change dist x.1 0 ≤ 1 ∧ dist x.2 0 ≤ 2
  exact ⟨le_of_not_gt fun h => ha (posCap.zero_of_le_dist h.le),
    le_of_not_gt fun h => hb (momCap.zero_of_le_dist h.le)⟩

theorem select_cone (hd : 0 < δ) (rev : Bool) :
    ∀ x ∈ tsupport (select δ rev), 1-2*δ ≤ orient rev * inner ℝ east x.2 := by
  have hc : IsClosed {x : ℂ × ℂ | 1-2*δ ≤ orient rev * x.2.re} :=
    isClosed_le continuous_const (by fun_prop)
  have he : tsupport (select δ rev) ⊆ {x : ℂ × ℂ | 1-2*δ ≤ orient rev * x.2.re} := by
    refine closure_minimal ?_ hc
    intro x hx
    change 1-2*δ ≤ orient rev * x.2.re
    by_contra! hn
    apply hx
    rw [select,gate,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn.le) (by positivity)),mul_zero]
  intro x hx
  rw [east_eq]
  exact he hx

theorem select_axis (δ : ℝ) (rev : Bool) (hx : ‖x.1‖ ≤ 1/2) (hp : ‖x.2‖ ≤ 1) :
    ∀ᶠ y in 𝓝 x, select δ rev y = gate δ rev y.2.re := by
  have h₁ : Continuous (fun y : ℂ × ℂ => ‖y.1‖) := continuous_fst.norm
  have h₂ : Continuous (fun y : ℂ × ℂ => ‖y.2‖) := continuous_snd.norm
  filter_upwards [h₁.continuousAt.eventually (Iio_mem_nhds (show ‖x.1‖ < 3/4 by linarith)),
    h₂.continuousAt.eventually (Iio_mem_nhds (show ‖x.2‖ < 3/2 by linarith))] with y hy hz
  rw [select,posCap.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right];exact le_of_lt hy),
    momCap.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right];exact le_of_lt hz),
    one_mul,one_mul]

theorem select_one (hd : 0 < δ) (rev : Bool) (hx : ‖x.1‖ ≤ 1/2) (hp : ‖x.2‖ ≤ 1)
    (he : 1-7*δ/4 < orient rev * x.2.re) :
    ∀ᶠ y in 𝓝 x, select δ rev y = 1 := by
  have hc : Continuous (fun y : ℂ × ℂ => orient rev * y.2.re) := by fun_prop
  filter_upwards [select_axis δ rev hx hp,hc.continuousAt.eventually (Ioi_mem_nhds he)] with y hy hz
  rw [hy,gate,Real.smoothTransition.one_of_one_le]
  apply (le_div_iff₀ (by positivity : 0 < δ/4)).mpr
  change 1-7*δ/4 < orient rev * y.2.re at hz
  linarith

theorem select_zero (hd : 0 < δ) (rev : Bool) (he : orient rev * x.2.re < 1-2*δ) :
    ∀ᶠ y in 𝓝 x, select δ rev y = 0 := by
  have hc : Continuous (fun y : ℂ × ℂ => orient rev * y.2.re) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds he)] with y hy
  change orient rev * y.2.re < 1-2*δ at hy
  rw [select,gate,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (by positivity)),mul_zero]

theorem select_sum (hd : 0 < δ) (hu : δ < 1/8) (hx : ‖x.1‖ ≤ 1/2)
    (hp : ‖x.2‖ ≤ 1) (he : 1-δ ≤ |x.2.re|) :
    ∀ᶠ y in 𝓝 x, select δ false y + select δ true y = 1 := by
  rcases le_total 0 x.2.re with hs|hs
  · rw [abs_of_nonneg hs] at he
    filter_upwards [select_one hd false hx hp (by simp [orient];linarith),
      select_zero hd true (x:=x) (by simp [orient];linarith)] with y hy hy'
    rw [hy,hy',add_zero]
  · rw [abs_of_nonpos hs] at he
    filter_upwards [select_one hd true hx hp (by simp [orient];linarith),
      select_zero hd false (x:=x) (by simp [orient];linarith)] with y hy hy'
    rw [hy,hy',zero_add]

structure Margin (h : LensData r p) (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ < 1/8
  chan : (medium h).Channel east north (-(1/4)) (1/4) (height h) (1-4*δ)
  patch : ∀ z ∈ tsupport (medium h).χ, 1-δ/2 ≤ 1 + (medium h).r z ∧
      ∀ ξ η : ℝ, |ξ| ≤ 1-δ → ξ^2+η^2 = 1 + (medium h).r z → Real.sqrt δ ≤ |η|

theorem margin_exists (h : LensData r p) : ∃ δ, Margin h δ := by
  obtain ⟨_,_,δ,hd,hu,hc,hp⟩ := disk_margin h
  exact ⟨δ,hd,hu,hc,hp⟩

theorem Margin.incident (m : Margin h δ) (rev : Bool) :
    Aperture h (select δ) rev (1-4*δ) (1-2*δ) :=
  ⟨m.chan,by linarith [m.pos],select_smooth m.pos rev,select_compact _ rev,select_cone m.pos rev⟩

abbrev wider (δ : ℝ) := 3*δ/2

theorem Margin.detector (m : Margin h δ) (rev : Bool) :
    Aperture h (select (wider δ)) (!rev) (1-4*δ) (1-3*δ) := by
  have hd : 0 < wider δ := by unfold wider; linarith [m.pos]
  refine ⟨m.chan,by linarith [m.pos],select_smooth hd _,select_compact _ _,?_⟩
  rw [show 1-3*δ = 1-2*wider δ by unfold wider;ring]
  exact select_cone hd _

theorem detector_one (hd : 0 < δ) (rev : Bool) (hx : ‖x.1‖ ≤ 1/2) (hp : ‖x.2‖ ≤ 1)
    (he : 1-5*δ/2 ≤ orient (!rev) * x.2.re) :
    ∀ᶠ y in 𝓝 x, select (wider δ) (!rev) y = 1 :=
  select_one (by unfold wider;positivity) _ hx hp (by unfold wider;linarith)

theorem actual_strips {F : ℝ → DiskOp} {A : Op ℂ LocalOp} {lee : LeeFlow (Phase ℂ)}
    {B : ℂ → ℂ} (o : Optics F A lee B) (m : Margin h δ) (J : ℕ) (rev : Bool) :
    StripInputs h F A (select δ) J rev :=
  strips o (m.incident rev) J

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
