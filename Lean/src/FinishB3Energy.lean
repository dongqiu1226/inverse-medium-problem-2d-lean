import FinishB3Velocity

/-! The first variation gains the missing derivative of travel time.
Work with squared length before restricting to separated endpoints. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior (Param media uniform_positive)
open Helmholtz.P1S5Polar (Joint)
open Incoming.Boundary Incoming.Boundary.Flow
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 1024

variable {S : Set Medium} {R r c : ℝ} {hs : SimpleFamily S}
  {m : Medium} {n : ℕ} {β : ℝ} {x y : Plane}

theorem lower_length (h : ValidPair m R x y) (hc : 0 < c) (hn : ∀ z, c ≤ m.n z) :
    Real.sqrt c * ‖x-y‖ ≤ distance m x y := by
  have hv (t : ℝ) : HasDerivAt (path m x y) (link m x y t).2 t :=
    (Helmholtz.Convexity.components h.sol t).1
  have hu (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      ‖deriv (path m x y) t‖ ≤ distance m x y / Real.sqrt c := by
    rw [(hv t).deriv,le_div_iff₀ (Real.sqrt_pos.mpr hc),mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hn _)) (norm_nonneg _)).trans_eq
      (h.speed t)
  have ht := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hv t).differentiableAt) hu (right_mem_Icc.mpr zero_le_one)
      (left_mem_Icc.mpr zero_le_one)
  rw [h.start,h.stop,zero_sub,norm_neg,norm_one,mul_one,le_div_iff₀ (Real.sqrt_pos.mpr hc),
    mul_comm] at ht
  exact ht

theorem lower_energy (h : ValidPair m R x y) (hc : 0 < c) (hn : ∀ z, c ≤ m.n z) :
    c * ‖x-y‖^2 ≤ energy m x y := by
  rw [← distance_sq,← Real.sq_sqrt hc.le,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (lower_length h hc hn) _

theorem energy_right (d : SmoothDisk m R) (hx : x ∈ ball (0:Plane) R)
    (hy : y ∈ ball (0:Plane) R) (v : Plane) :
    fderiv ℝ (energy m x) y v = -2*m.n y * inner ℝ (velocity m y x) v := by
  have hh := valid (p:=(x,y)) d.simple ⟨hx,hy⟩
  rw [d.energy_deriv hx hy,velocity,hh.reverse,back,sub_zero,inner_neg_left]
  ring

def momentum (p : ℝ × Plane) : Plane →L[ℝ] ℝ :=
  (-2*p.1) • (InnerProductSpace.toDual ℝ Plane) p.2

theorem momentum_smooth : ContDiff ℝ ∞ momentum :=
  (contDiff_const.mul contDiff_fst).smul ((InnerProductSpace.toDual ℝ Plane).contDiff.comp
    contDiff_snd)

def covector (m : Medium) (p : Joint) :=
  (momentum (m.n p.1,velocity m p.1 p.2)).comp (ContinuousLinearMap.fst ℝ Plane Plane)
    + (momentum (m.n p.2,velocity m p.2 p.1)).comp (ContinuousLinearMap.snd ℝ Plane Plane)

theorem energy_differential (d : SmoothDisk m R) (p : Joint) (hp : p ∈ openPairs R) :
    HasFDerivAt (Function.uncurry (energy m)) (covector m p) p := by
  obtain ⟨x,y⟩ := p
  have hc : ContDiffAt ℝ 1 (Function.uncurry (energy m)) (x,y) :=
    (((d.simple.2.1.comp contDiff_fst).contDiffAt).of_le (by norm_num)).mul
      (((d.launch _ hp).of_le (by norm_num)).norm_sq ℝ)
  have hg := (hc.differentiableAt one_ne_zero).hasFDerivAt
  have hl := hg.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x y)
  have hr := hg.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) x y)
  have he : energy m y =ᶠ[𝓝 x] fun w => energy m w y := by
    filter_upwards [isOpen_ball.mem_nhds hp.1] with w hw
    rw [← distance_sq,← distance_sq,(valid (p:=(w,y)) d.simple ⟨hw,hp.2⟩).symmetric]
  have hu := (hl.congr_of_eventuallyEq he).fderiv
  have hv : fderiv ℝ (energy m x) y =
      (fderiv ℝ (Function.uncurry (energy m)) (x,y)).comp (ContinuousLinearMap.inr ℝ Plane Plane) :=
    hr.fderiv
  suffices h : fderiv ℝ (Function.uncurry (energy m)) (x,y) = covector m (x,y) by
    exact h ▸ hg
  apply ContinuousLinearMap.ext
  intro v
  have h₁ := energy_right d hp.2 hp.1 v.1
  have h₂ := energy_right d hp.1 hp.2 v.2
  rw [hu] at h₁
  rw [hv] at h₂
  have he' : v = (ContinuousLinearMap.inl ℝ Plane Plane) v.1 +
      (ContinuousLinearMap.inr ℝ Plane Plane) v.2 := by ext <;> simp
  conv_lhs => rw [he',map_add]
  exact congrArg₂ (· + ·) h₁ h₂

theorem Geometry.energy_jets (h : Geometry hs R) (hr : r < R)
    (hm : MetricJets S (n+2) β) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets (n+2) β (ball (0:Joint) r) (fun i : S => Function.uncurry (energy i.val)) := by
  have h₁ := h.launch hr hm hb hu
  have h₂ := h.reversed hr hm hb hu
  unfold MetricJets at hm
  let X := ContinuousLinearMap.fst ℝ Plane Plane
  let Y := ContinuousLinearMap.snd ℝ Plane Plane
  have hX := hm.down.compose isOpen_ball hb (Jets.dilation r X hb hu)
    (linear_modulus _ _) (fun _ _ _ => mem_univ _)
  have hY := hm.down.compose isOpen_ball hb (Jets.dilation r Y hb hu)
    (linear_modulus _ _) (fun _ _ _ => mem_univ _)
  have ha := hX.prod isOpen_ball h₁
  have hz : Jets (n+1) β (ball (0:Joint) r) (fun i : S => Function.uncurry (energy i.val)) :=
    ha.finite_smooth isOpen_ball (g:=fun p : ℝ × Plane => p.1*‖p.2‖^2)
      (contDiff_fst.mul (contDiff_snd.norm_sq ℝ))
  have hd : Jets (n+1) β (ball (0:Joint) r) (fun i : S => covector i.val) :=
    ((ha.finite_smooth isOpen_ball momentum_smooth).linear isOpen_ball
      ((ContinuousLinearMap.compL ℝ Joint Plane ℝ).flip X)).add isOpen_ball
    (((hY.prod isOpen_ball h₂).finite_smooth isOpen_ball momentum_smooth).linear
      isOpen_ball ((ContinuousLinearMap.compL ℝ Joint Plane ℝ).flip Y))
  refine Jets.raise isOpen_ball hz.step hd ?_
  intro i p hp
  exact energy_differential (h.disk i) p (by rw [openPairs_eq]; exact ball_subset_ball hr.le hp)

#print axioms Geometry.energy_jets
end Helmholtz.Simple.Upper.Uniform
end
