import FinishB1Defect
import FinishB1Averages

/-! The quotient is taken only in the radial variable. At the
zero face its local chart is an average of the radial derivative over
a compact segment. Away from zero it is the ordinary quotient at two
endpoints, using possibly different charts. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric MeasureTheory
open Helmholtz.P1S5Polar (Polar)
open Helmholtz.WFB1.Paths (line base quotient quotient_zero)
open Jets (r e face face_smooth base_eq divided)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

theorem quotient_local {f : Polar → ℝ} {p : Polar}
    (h : ∀ t : I, ContDiffAt ℝ 1 f (line r e p t)) :
    divided f p = quotient r e f p := by
  by_cases hz : p.2.1 = 0
  · rw [divided,if_pos hz,quotient_zero r e _ (show r p = 0 from hz)]
  let g := fun s => fderiv ℝ f (line r e p s) e
  have hl : Continuous (line r e p) := by unfold line; fun_prop
  have hc : ContinuousOn g (Icc 0 1) := by
    intro s hs
    have hd := ((h ⟨s,hs⟩).fderiv_right (m:=0) (by norm_num)).continuousAt
    exact ((hd.comp hl.continuousAt).clm_apply continuousAt_const).continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (f ∘ line r e p) (r p * g s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hp : HasDerivAt (line r e p) (r p • e) s := by
      simpa only [one_mul] using! (((hasDerivAt_id' s).mul_const (r p)).smul_const e).const_add
        (base r e p)
    simpa only [map_smul,smul_eq_mul,g] using
      ((h ⟨s,hs⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hp
  have hi : IntervalIntegrable (fun s => r p * g s) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul hc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_subtype measurableSet_Icc] at he
  have h₁ : line r e p 1 = p := by simp [line,base]
  have h₀ : line r e p 0 = face p := by simp [line,base_eq]
  simp only [Function.comp_apply,h₁,h₀] at he
  change p.2.1 * quotient r e f p = f p - f (face p) at he
  rw [divided,if_neg hz,← he,mul_comm,mul_div_cancel_right₀ _ hz]

variable {A : Type} [TopologicalSpace A] {c : A → Model}
  {f : A → Polar → ℝ} {k : A} {p : Polar}

theorem Chart.around {i : ℕ} (h : Chart c i f (k,p)) (hc : Continuous c) :
    ∀ᶠ z in 𝓝 (k,p), Chart c i f z := by
  obtain ⟨G,hG,he⟩ := h
  have hemb : Continuous (embed (E:=Polar) c) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  filter_upwards [eventually_eventually_nhds.mpr he,
    (hemb.tendsto (k,p)).eventually (hG.eventually (by simp))] with z hz hz'
  exact ⟨G,hz',hz⟩

def along (z : Input × ℝ) := (z.1.1,line r e z.1.2 z.2)

theorem along_smooth : ContDiff ℝ 2 along := by
  unfold along line base
  fun_prop

theorem ray_zero {p : Polar} (hp : p.2.1 = 0) (t : ℝ) : line r e p t = p := by
  have h : r p = 0 := hp
  simp [line,base,h]

theorem Chart.divide_zero (h : Chart c 3 f (k,p)) (hc : Continuous c) (hp : p.2.1 = 0) :
    Chart c 2 (fun a => divided (f a)) (k,p) := by
  obtain ⟨D,hD,h'⟩ := h.deriv hc (s:=2) (by norm_num)
  let G := fun z : Input × ℝ => D (along z) e
  have hG : Average.family 2 G (embed c (k,p)) := by
    intro t
    have hz : along (embed c (k,p),t.val) = embed c (k,p) := Prod.ext rfl (ray_zero hp t.val)
    have hd : ContDiffAt ℝ 2 D (along (embed c (k,p),t.val)) := hz.symm ▸ hD
    exact ((hd.comp _ along_smooth.contDiffAt).clm_apply contDiffAt_const).of_le (by norm_num)
  refine ⟨Average.average G,(Average.smooth hG).of_le (by norm_num),?_⟩
  have h₀ : Chart c (3:ℕ) f (k,p) := by simpa using h
  let L := fun z : (A × Polar) × ℝ => (z.1.1,line r e z.1.2 z.2)
  have hL : Continuous L := by unfold L line base; fun_prop
  have hu : ∀ᶠ z in 𝓝 (k,p), ∀ t : I,
      Chart c (3:ℕ) f (z.1,line r e z.2 t) ∧
      fderiv ℝ (f z.1) (line r e z.2 t) = D (c z.1,line r e z.2 t) := by
    apply Average.tube (P:=fun q : (A × Polar) × ℝ =>
      Chart c (3:ℕ) f (L q) ∧ fderiv ℝ (f (L q).1) (L q).2 = D (embed c (L q)))
    intro t
    have ht := hL.tendsto ((k,p),t.val)
    rw [show L ((k,p),t.val) = (k,p) from Prod.ext rfl (ray_zero hp _)] at ht
    exact ht.eventually ((h₀.around hc).and h')
  filter_upwards [hu] with z hz
  rw [quotient_local (fun t => (hz t).1.regular.of_le (by norm_num))]
  exact integral_congr_ae (Eventually.of_forall fun t => congrArg
    (fun l : Polar →L[ℝ] ℝ => l e) (hz t).2)

theorem Chart.divide (h : Chart c 3 f (k,p)) (hc : Continuous c)
    (h' : Chart c 3 f (k,face p)) : Chart c 2 (fun a => divided (f a)) (k,p) := by
  by_cases hp : p.2.1 = 0
  · exact h.divide_zero hc hp
  obtain ⟨G,hG,he⟩ := h
  obtain ⟨H,hH,he'⟩ := h'.restrict (g:=face) (y:=p) rfl
    (face_smooth.of_le (by norm_cast : (3:ℕ∞ω) ≤ ∞)).contDiffAt
  have hr : ContDiffAt ℝ 3 (fun z : Input => z.2.2.1) (c k,p) :=
    contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
  refine ⟨fun z => (G z-H z)/z.2.2.1,
    ((hG.sub hH).div hr hp).of_le (by norm_num),?_⟩
  filter_upwards [he,he',((continuous_snd.snd.fst : Continuous
    (fun z : A × Polar => z.2.2.1)).continuousAt (x:=(k,p))).eventually_ne hp] with z h₁ h₂ h₃
  rw [divided,if_neg h₃,h₁,h₂] <;> rfl

#print axioms Chart.divide
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
