import HourESmall

/-! Main 2074–2078. A direct calibration for straight chords missing
the support. Its transverse term compensates the possible decrease in
speed inside the obstacle. Only the C² bound enters this argument. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data Metric
open Helmholtz.Simple.OpticalVariation
open Helmholtz.Concentration.P1S5Geometry (closeTwo flatHalf arcDistance observedChords)
open Helmholtz.Concentration.Lines.Endpoint (circlePoint circlePoint_norm)
open Helmholtz.Concentration.BTwo (flux traceFlux velocity)
open Helmholtz.P1ChordArea (Pair)
open scoped Real ContDiff
set_option maxHeartbeats 2100000

variable {B M c : ℝ} {n : Medium} {p q e v : Plane}

def wallE (e v : Plane) (c : ℝ) (x : Plane) :=
  inner ℝ e x * (inner ℝ v x-c)^2

theorem wallE_cont (e v : Plane) (c : ℝ) : ContDiff ℝ 1 (wallE e v c) :=
  (innerSL ℝ e).contDiff.mul (((innerSL ℝ v).contDiff.sub contDiff_const).pow 2)

theorem wallE_rate (e v : Plane) (c : ℝ) (x w : Plane) :
    fderiv ℝ (wallE e v c) x w =
      inner ℝ e w * (inner ℝ v x-c)^2 +
      inner ℝ e x * (2*(inner ℝ v x-c)*inner ℝ v w) := by
  let γ := fun t : ℝ => x+t • w
  have hγ : HasDerivAt γ w 0 := by
    simpa only [γ,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have h0 : γ 0 = x := by simp [γ]
  have hw := ((wallE_cont e v c).differentiable one_ne_zero (γ 0)).hasFDerivAt
  have h := hw.comp_hasDerivAt (0:ℝ) hγ
  have h₁ := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  have h₂ := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  have hh := h.unique (h₁.mul ((h₂.sub_const c).pow 2))
  simpa only [Function.comp_apply,h0,innerSL_apply_apply,Nat.cast_ofNat,
    Nat.reduceSub,pow_one] using hh

theorem wallE_norm (hm : 0 ≤ M) (hM : 8*M*B^2 ≤ 1)
    (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ e v = 0)
    {s d : ℝ} (hs : |s| ≤ B) (hd : |d| ≤ 2*B) :
    ‖(1-M*d^2) • e + (-2*M*s*d) • v‖^2 ≤ 1-M*d^2 := by
  have ha : d^2 + 4*s^2 ≤ 8*B^2 := by
    nlinarith only [sq_abs d,sq_abs s,pow_le_pow_left₀ (abs_nonneg _) hs 2,
      pow_le_pow_left₀ (abs_nonneg _) hd 2]
  have hb : M*(d^2+4*s^2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ha hm).trans (by linarith)
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,
    norm_smul,norm_smul,he,hv,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hm (sq_nonneg d))]

theorem wallE_calibration (hn : closeTwo n.n M) (hf : flatHalf n.n)
    (hM : 8*M*B^2 ≤ 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (ho : inner ℝ e v = 0) (hc : 1/2 < c) (hc' : c ≤ B)
    (x : Plane) (hx : x ∈ disk B) (w : Plane) :
    flux (wallE e v c) e (-M) x w ≤ Real.sqrt (n.n x)*‖w‖ := by
  let s := inner ℝ e x
  let d := inner ℝ v x-c
  let g := (1-M*d^2) • e + (-2*M*s*d) • v
  have hs : |s| ≤ B := (abs_real_inner_le_norm e x).trans
    (by rw [he,one_mul]; exact mem_closedBall_zero_iff.mp hx)
  have hd : |d| ≤ 2*B := by
    have hh := abs_real_inner_le_norm v x
    rw [hv,one_mul] at hh
    have hh' := hh.trans (mem_closedBall_zero_iff.mp hx)
    unfold d
    linarith [abs_sub (inner ℝ v x) c,abs_of_pos (by linarith : 0 < c)]
  have hsq : ‖g‖^2 ≤ n.n x :=
    (wallE_norm hn.sign hM he hv ho hs hd).trans (halfE_quadratic hn hf hv hc x)
  have hg : ‖g‖ ≤ Real.sqrt (n.n x) := Real.le_sqrt_of_sq_le hsq
  have hflux : flux (wallE e v c) e (-M) x w = inner ℝ g w := by
    rw [flux,wallE_rate]
    unfold g s d
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    ring
  rw [hflux]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm g w)).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _))

theorem outsideE_frame (hp : ‖p‖ = B) (hq : ‖q‖ = B) (hne : q ≠ p)
    (hh : 1/2 < ‖segE p q (1/2)‖) :
    ∃ e v : Plane, ∃ c : ℝ, ‖e‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ e v = 0 ∧
      ‖q-p‖ • e = q-p ∧ 1/2 < c ∧ c ≤ B ∧ inner ℝ v p = c ∧ inner ℝ v q = c := by
  let m := segE p q (1/2)
  have hm : 0 < ‖m‖ := lt_trans (by norm_num : (0:ℝ)<1/2) hh
  have hd : 0 < ‖q-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨e,he,he'⟩ := unitE_direction (q-p)
  obtain ⟨v,hv,hv'⟩ := unitE_direction m
  have hm' : inner ℝ m (q-p) = 0 := by
    unfold m segE
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm p q,hp,hq]
    ring
  have ho : inner ℝ v (q-p) = 0 := by
    rw [← hv',real_inner_smul_left] at hm'
    exact (mul_eq_zero.mp hm').resolve_left hm.ne'
  have ho' : inner ℝ e v = 0 := by
    rw [← he',real_inner_smul_right,real_inner_comm e v] at ho
    exact (mul_eq_zero.mp ho).resolve_left hd.ne'
  have hpq : inner ℝ v q = inner ℝ v p := by
    rw [inner_sub_right] at ho
    exact sub_eq_zero.mp ho
  have hc : inner ℝ v p = ‖m‖ := by
    calc
      _ = inner ℝ v m := by
        unfold m segE
        rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hpq]
        ring
      _ = inner ℝ v (‖m‖ • v) := by rw [hv']
      _ = _ := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hv]; ring
  have hB := (le_abs_self _).trans (abs_real_inner_le_norm v p)
  rw [hc,hv,hp,one_mul] at hB
  exact ⟨e,v,‖m‖,he,hv,ho',he',hh,hB,hc,hpq.trans hc⟩

theorem outsideE (hn : closeTwo n.n M) (hf : flatHalf n.n)
    (hb : 0 < B) (hm : M ≤ 1/2) (hM : 8*M*B^2 ≤ 1)
    {z : Pair} (hz : z ∉ observedChords B) :
    arcDistance B n z = ‖circlePoint B z.2-circlePoint B z.1‖ := by
  let p := circlePoint B z.1
  let q := circlePoint B z.2
  have hp : ‖p‖ = B := circlePoint_norm hb _
  have hq : ‖q‖ = B := circlePoint_norm hb _
  have h₁ : p ∈ disk B := mem_closedBall_zero_iff.mpr hp.le
  have h₂ : q ∈ disk B := mem_closedBall_zero_iff.mpr hq.le
  have hline := admissibleE_seg h₁ h₂
  have hh (t : ℝ) (ht : t ∈ seg) : 1/2 < ‖segE p q t‖ :=
    lt_of_not_ge (fun h => hz ⟨t,ht,h⟩)
  change distance B p q n.n = ‖q-p‖
  by_cases heq : q = p
  · have h := lengthE_relative hn hm h₁ h₂
    rw [heq,sub_self,norm_zero,mul_zero] at h
    rw [heq,sub_self,norm_zero]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  obtain ⟨e,v,c,he,hv,ho,he',hc,hc',hvp,hvq⟩ :=
    outsideE_frame hp hq heq (hh _ ⟨by norm_num,by norm_num⟩)
  have ht := lowerE_length (wallE_cont e v c) h₁ h₂ n e (-M)
    (wallE_calibration hn hf hM he hv ho hc hc')
  simp only [wallE,hvp,hvq,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,add_zero,innerE_chord he he'] at ht
  refine le_antisymm ((competitor hline n.n).trans ?_) ht
  have hi : (∫ _t in (0:ℝ)..1, ‖q-p‖) = ‖q-p‖ := by simp
  refine le_of_eq ((intervalIntegral.integral_congr ?_).trans hi)
  intro t hu
  have ht' : t ∈ seg := by simpa [uIcc_of_le zero_le_one] using hu
  have hd : derivWithin (segE p q) seg t = q-p :=
    (segE_diff p q t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht')
  change Real.sqrt (n.n (segE p q t))*‖derivWithin (segE p q) seg t‖ = _
  rw [hd,hf _ (hh t ht'),Real.sqrt_one,one_mul]

end Helmholtz.P1S5Flow.Perturb
end
