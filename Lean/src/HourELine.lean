import HourEKernel

/-! main.tex 2139–2142. Two integrations by parts on affine time.
The identity is multiplied by the square of the frequency, so it
remains valid for a vertical chord or coincident endpoints. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data Metric
open Helmholtz.P1ChordArea (Pair)
open Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Concentration.Lines.Endpoint (circlePoint circlePoint_norm)
open scoped Real ContDiff
set_option maxHeartbeats 2000000

theorem ibpE_two {A P Q θ : ℝ → ℝ} {b : ℝ}
    (hA : ∀ t, HasDerivAt A (P t) t) (hP : ∀ t, HasDerivAt P (Q t) t)
    (hQ : Continuous Q) (hθ : ∀ t, HasDerivAt θ b t)
    (ha : A 0 = 0) (hb : A 1 = 0) (hp : P 0 = 0) (hq : P 1 = 0) :
    b^2*(∫ t in (0:ℝ)..1, A t * Real.cos (θ t)) =
      -(∫ t in (0:ℝ)..1, Q t * Real.cos (θ t)) := by
  let F := fun t => P t * Real.cos (θ t) + b*(A t * Real.sin (θ t))
  have hd (t : ℝ) : HasDerivAt F
      (b^2*(A t * Real.cos (θ t)) + Q t * Real.cos (θ t)) t := by
    have hc := (Real.hasDerivAt_cos _).comp t (hθ t)
    have hs := (Real.hasDerivAt_sin _).comp t (hθ t)
    convert ((hP t).mul hc).add (((hA t).mul hs).const_mul b) using 1 <;> try rfl
    simp only [Function.comp_apply]
    ring
  have h₁ : Continuous A := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have h₂ : Continuous θ := continuous_iff_continuousAt.mpr fun t => (hθ t).continuousAt
  have hi := ((h₁.mul (Real.continuous_cos.comp h₂)).intervalIntegrable (μ:=volume) 0 1).const_mul (b^2)
  have hj := (hQ.mul (Real.continuous_cos.comp h₂)).intervalIntegrable (μ:=volume) 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hi.add hj)
  have hsum := intervalIntegral.integral_add hi hj
  simp only [Pi.mul_apply, Function.comp_apply] at hsum
  rw [hsum,intervalIntegral.integral_const_mul] at he
  exact eq_neg_of_add_eq_zero_left (by simpa [F,ha,hb,hp,hq] using he)

def segE (p q : Plane) (t : ℝ) := (1-t) • p + t • q

theorem segE_diff (p q : Plane) (t : ℝ) : HasDerivAt (segE p q) (q-p) t := by
  have h := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).smul_const p).add
    ((hasDerivAt_id' t).smul_const q)
  unfold segE
  simpa only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,zero_sub,neg_smul,one_smul,sub_eq_neg_add,add_zero] using! h

theorem profileE_support : tsupport (fun z : Plane => profile z) ⊆ closedBall 0 (1/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra! ht
  exact hz (profile_off ht.le)

def curvatureE (p q : Plane) (t : ℝ) :=
  fderiv ℝ (fderiv ℝ (fun z : Plane => profile z)) (segE p q t) (q-p) (q-p)

theorem segE_ibp {p q : Plane} (hp : 1/2 < ‖p‖) (hq : 1/2 < ‖q‖) (N : ℝ) :
    (N*(q 0-p 0))^2*(∫ t in (0:ℝ)..1, oscillatory N (segE p q t)) =
      -(∫ t in (0:ℝ)..1, curvatureE p q t * Real.cos (N*segE p q t 0)) := by
  let f : Plane → ℝ := fun z => profile z
  let P := fun t => fderiv ℝ f (segE p q t) (q-p)
  have hf : ContDiff ℝ 2 f := profile.contDiff
  have hg : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hz (z : Plane) (h : 1/2 < ‖z‖) : fderiv ℝ f z = 0 := by
    apply fderiv_of_notMem_tsupport
    intro he
    have h' := profileE_support he
    rw [mem_closedBall,dist_zero_right] at h'
    exact h.not_ge h'
  apply ibpE_two (A:=fun t => f (segE p q t)) (P:=P) (Q:=curvatureE p q)
    (θ:=fun t => N*segE p q t 0)
  · intro t
    exact ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t (segE_diff p q t)
  · intro t
    have hd := (((hg.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t
      (segE_diff p q t)).clm_apply (hasDerivAt_const t (q-p))
    rw [map_zero,add_zero] at hd
    exact hd
  · have hs : Continuous (segE p q) := by unfold segE; fun_prop
    exact (((hg.continuous_fderiv one_ne_zero).comp hs).clm_apply continuous_const).clm_apply
      continuous_const
  · intro t
    let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
    exact (L.hasFDerivAt.comp_hasDerivAt t (segE_diff p q t)).const_mul N
  · simpa [segE,f] using profile_off hp.le
  · simpa [segE,f] using profile_off hq.le
  · simp [P,segE,hz p hp]
  · simp [P,segE,hz q hq]

def curvatureBoundE (M : ℝ) : Prop :=
  ∀ z : Plane, ‖fderiv ℝ (fderiv ℝ (fun w : Plane => profile w)) z‖ ≤ M

theorem curvatureBoundE_exists : ∃ M : ℝ, 0 < M ∧ curvatureBoundE M := by
  obtain ⟨M,hM,h⟩ := compact_derivatives (N:=2) profile.hasCompactSupport profile.contDiff
  refine ⟨M,hM,?_⟩
  intro z
  have he := norm_iteratedFDeriv_fderiv (𝕜:=ℝ) (n:=1)
    (f:=fun w : Plane => profile w) (x:=z)
  rw [norm_iteratedFDeriv_one] at he
  exact he.trans_le (h 2 le_rfl z)

theorem unitE_bound {f : ℝ → ℝ} {M : ℝ} (h : ∀ t, |f t| ≤ M) :
    |∫ t in (0:ℝ)..1, f t| ≤ M := by
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=1) (f:=f) (C:=M) (fun t _ => by rw [Real.norm_eq_abs]; exact h t)
  simpa [Real.norm_eq_abs] using ht

theorem segE_decay {p q : Plane} (hp : 1/2 < ‖p‖) (hq : 1/2 < ‖q‖)
    {M : ℝ} (hm : curvatureBoundE M) (N : ℝ) :
    (N*(q 0-p 0))^2*|∫ t in (0:ℝ)..1, oscillatory N (segE p q t)| ≤ M*‖q-p‖^2 := by
  rw [← abs_of_nonneg (sq_nonneg (N*(q 0-p 0))),← abs_mul,segE_ibp hp hq,abs_neg]
  apply unitE_bound
  intro t
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
  unfold curvatureE
  rw [← Real.norm_eq_abs,pow_two,← mul_assoc]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _))) (norm_nonneg _)

theorem chordE_coord {B : ℝ} (hB : 0 < B) (x y : ℝ) :
    |circlePoint B y 0-circlePoint B x 0| =
      ‖circlePoint B y-circlePoint B x‖ * |Real.sin (angleE B x y)| := by
  rw [circle_difference hB]
  change |B*Real.cos (y/B)-B*Real.cos (x/B)| = _
  have he : Real.cos (y/B)-Real.cos (x/B) =
      -2*Real.sin (angleE B x y)*Real.sin ((y/B-x/B)/2) := by
    have h₁ := Real.cos_add (angleE B x y) ((y/B-x/B)/2)
    have h₂ := Real.cos_sub (angleE B x y) ((y/B-x/B)/2)
    rw [show angleE B x y + (y/B-x/B)/2 = y/B by unfold angleE; ring] at h₁
    rw [show angleE B x y - (y/B-x/B)/2 = x/B by unfold angleE; ring] at h₂
    rw [h₁,h₂]
    ring
  rw [← mul_sub,he,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos hB,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem segE_window {B M : ℝ} (hB : 1/2 < B) (hm : curvatureBoundE M)
    (N : ℝ) (x : Pair) :
    let p := circlePoint B x.1
    let q := circlePoint B x.2
    |∫ t in (0:ℝ)..1, oscillatory N (segE p q t)| ≤
      (1+M)*windowE (N*Real.sin (angleE B x.1 x.2)) ∨ q=p := by
  intro p q
  by_cases hpq : q = p
  · exact Or.inr hpq
  left
  have h₀ : 0 < B := by linarith
  have hp : 1/2 < ‖p‖ := by unfold p; rwa [circlePoint_norm h₀]
  have hq : 1/2 < ‖q‖ := by unfold q; rwa [circlePoint_norm h₀]
  have hd := segE_decay hp hq hm N
  have he : (N*(q 0-p 0))^2 = ‖q-p‖^2*(N*Real.sin (angleE B x.1 x.2))^2 := by
    rw [mul_pow,← sq_abs (q 0-p 0),chordE_coord h₀,mul_pow,sq_abs]
    ring
  rw [he,mul_assoc,mul_comm M] at hd
  have hd' := le_of_mul_le_mul_left hd (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq)) 2)
  have h₁ : |∫ t in (0:ℝ)..1, oscillatory N (segE p q t)| ≤ 1 := by
    apply unitE_bound
    intro t
    rw [oscillatory,abs_mul,abs_of_nonneg profile.nonneg]
    exact (mul_le_of_le_one_right profile.nonneg (Real.abs_cos_le_one _)).trans
      profile.le_one
  unfold windowE
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith

end Helmholtz.P1S5Flow.Perturb
end
