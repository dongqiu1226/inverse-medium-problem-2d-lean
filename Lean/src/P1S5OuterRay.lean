import P1S5OuterLaw

/-!
Class C. Lemma 5.9, source/main.tex 3221–3231.
Isolated physical ray estimates adapted from OuRay, OuConvexity, OuRayLength, OuMinimizer.
The independent argument avoids the wave and field dependencies.
-/
/-! Paper 3219–3229. Global affine parameter and constant optical speed.
The classical input is unrestricted Hopf–Rinow for a complete conformal
metric on the plane, together with the Euler equation. The disk, inner
crossings, angle restriction and measure estimate are not inputs. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

structure Ray (n : Medium) where
  x : Arc
  v : Arc
  a : Arc
  len : ℝ
  hx : ∀ t, HasDerivAt x (v t) t
  hv : ∀ t, HasDerivAt v (a t) t
  law : ∀ t, opticalLaw n (x t) (v t) (a t)
  speed : ∀ t, Real.sqrt (n (x t)) * ‖v t‖ = len

def WholePlaneMinima : Prop :=
  ∀ n : Medium, ContDiff ℝ 2 n → (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ n x) →
    ∀ z w : Plane, ∃ g : Ray n, g.x 0 = z ∧ g.x 1 = w ∧
      ∀ γ : Arc, ContDiffOn ℝ 1 γ seg → γ 0 = z → γ 1 = w →
        g.len ≤ length n γ

def flatHalf (n : Medium) : Prop := ∀ x, 1/2 < ‖x‖ → n x = 1

variable {n : Medium} {e : ℝ}

theorem flatHalf.derivative (hf : flatHalf n) {z : Plane} (hz : 1/2 < ‖z‖) :
    fderiv ℝ n z = 0 := by
  have he : n =ᶠ[𝓝 z] fun _ ↦ 1 := by
    filter_upwards [continuous_norm.continuousAt (x:=z) (lt_mem_nhds hz)] with y hy
    exact hf y hy
  rw [he.fderiv_eq]
  simp

theorem Ray.pos_diff (g : Ray n) : Differentiable ℝ g.x :=
  fun t ↦ (g.hx t).differentiableAt

theorem Ray.vel_diff (g : Ray n) : Differentiable ℝ g.v :=
  fun t ↦ (g.hv t).differentiableAt

theorem Ray.regular (g : Ray n) : ContDiff ℝ 1 g.x := by
  apply contDiff_one_iff_deriv.mpr
  have h : deriv g.x = g.v := funext fun t ↦ (g.hx t).deriv
  exact ⟨g.pos_diff,by rw [h]; exact g.vel_diff.continuous⟩

theorem Ray.nonnegative (g : Ray n) : 0 ≤ g.len := by
  rw [← g.speed 0]
  exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

def Ray.reparam (g : Ray n) (s t : ℝ) : Ray n where
  x := fun u ↦ g.x (s+(t-s)*u)
  v := fun u ↦ (t-s) • g.v (s+(t-s)*u)
  a := fun u ↦ ((t-s)^2) • g.a (s+(t-s)*u)
  len := |t-s| * g.len
  hx := by
    intro u
    have hd := (((hasDerivAt_id u).const_mul (t-s)).const_add s)
    simpa [Function.comp_def] using (g.hx (s+(t-s)*u)).scomp u hd
  hv := by
    intro u
    have hd := (((hasDerivAt_id u).const_mul (t-s)).const_add s)
    simpa [Function.comp_def,smul_smul,sq,Pi.smul_def] using!
      (((g.hv (s+(t-s)*u)).scomp u hd).const_smul (t-s))
  law := fun u ↦ (g.law _).scale (t-s)
  speed := by
    intro u
    rw [norm_smul,Real.norm_eq_abs,mul_left_comm,g.speed]

theorem Ray.reparam_first (g : Ray n) (s t : ℝ) : (g.reparam s t).x 0 = g.x s := by
  simp [Ray.reparam]

theorem Ray.reparam_last (g : Ray n) (s t : ℝ) : (g.reparam s t).x 1 = g.x t := by
  simp [Ray.reparam]

#print axioms flatHalf.derivative
#print axioms Ray.pos_diff
#print axioms Ray.vel_diff
#print axioms Ray.regular
#print axioms Ray.nonnegative
#print axioms Ray.reparam_first
#print axioms Ray.reparam_last
end Helmholtz.Concentration.P1S5Geometry
end

/-! Lemma 5.9, line 3222. Convexity of the squared radial coordinate on
the entire extended geodesic. This gives a disk competitor and a lower
bound for the radial speed at the outer crossings. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

variable {n : Medium} {e : ℝ}

def Ray.rad (g : Ray n) (t : ℝ) := ‖g.x t‖^2

def Ray.radSlope (g : Ray n) (t : ℝ) := 2*inner ℝ (g.v t) (g.x t)

theorem Ray.rad_derivative (g : Ray n) (t : ℝ) :
    HasDerivAt g.rad (g.radSlope t) t := by
  have he : g.rad = fun s ↦ inner ℝ (g.x s) (g.x s) :=
    funext fun s ↦ (real_inner_self_eq_norm_sq _).symm
  rw [he]
  have h := (g.hx t).inner ℝ (g.hx t)
  simpa only [Ray.radSlope,real_inner_comm (g.x t),two_mul] using h

theorem Ray.slope_derivative (g : Ray n) (t : ℝ) :
    HasDerivAt g.radSlope
      (2*(inner ℝ (g.a t) (g.x t) + ‖g.v t‖^2)) t := by
  have h := ((g.hv t).inner ℝ (g.hx t)).const_mul 2
  simpa only [Ray.radSlope,real_inner_self_eq_norm_sq,add_comm] using! h

theorem Ray.slope_sign (g : Ray n) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hf : flatHalf n) (t : ℝ) : 0 ≤ deriv g.radSlope t := by
  rw [(g.slope_derivative t).deriv]
  by_cases h : 1/2 < ‖g.x t‖
  · have ha : g.a t = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      apply self_test (hn.range he (g.x t)).1 le_rfl
      intro u
      rw [g.law t u,hf.derivative h]
      simp
    rw [ha,inner_zero_left,zero_add]
    positivity
  · have hd := euler_bound hn he (g.law t)
    have hr : ‖g.x t‖ ≤ 1/2 := le_of_not_gt h
    have hx := (abs_real_inner_le_norm (g.a t) (g.x t)).trans
      (mul_le_mul hd hr (norm_nonneg _) (by have := hn.sign; positivity))
    have hm := (abs_le.mp hx).1
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg ‖g.v t‖)]

theorem Ray.radius_convex (g : Ray n) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hf : flatHalf n) : ConvexOn ℝ univ g.rad := by
  have hd : Differentiable ℝ g.rad := fun t ↦ (g.rad_derivative t).differentiableAt
  have hv : Differentiable ℝ g.radSlope := fun t ↦ (g.slope_derivative t).differentiableAt
  have heq : deriv g.rad = g.radSlope := funext fun t ↦ (g.rad_derivative t).deriv
  apply convexOn_of_deriv2_nonneg convex_univ hd.continuous.continuousOn hd.differentiableOn
  · rw [heq]
    exact hv.differentiableOn
  · intro z _
    change 0 ≤ deriv (deriv g.rad) z
    rw [heq]
    exact g.slope_sign hn he hf z

theorem Ray.radius_interval (g : Ray n) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hf : flatHalf n) {s t R : ℝ} (hs : ‖g.x s‖ ≤ R) (ht : ‖g.x t‖ ≤ R)
    (hst : s ≤ t) {u : ℝ} (hu : u ∈ Icc s t) :
    ‖g.x u‖ ≤ R := by
  have hp := (norm_nonneg _).trans hs
  by_cases h : s = t
  · rw [show u = s by obtain ⟨_,_⟩ := hu; linarith]
    exact hs
  have hd : 0 < t-s := sub_pos.mpr (lt_of_le_of_ne hst h)
  let α := (t-u)/(t-s)
  let β := (u-s)/(t-s)
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hu.2) hd.le
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hu.1) hd.le
  have ha : α+β = 1 := by unfold α β; field_simp; ring
  have hv : α • s + β • t = u := by unfold α β; rw [smul_eq_mul,smul_eq_mul]; field_simp; ring
  have hb := (g.radius_convex hn he hf).2 (mem_univ s) (mem_univ t) hα hβ ha
  rw [hv,smul_eq_mul,smul_eq_mul] at hb
  have hl := hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) hα)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) hβ))
  rw [← add_mul,ha,one_mul,Ray.rad] at hl
  nlinarith [norm_nonneg (g.x u)]

#print axioms Ray.rad_derivative
#print axioms Ray.slope_derivative
#print axioms Ray.slope_sign
#print axioms Ray.radius_convex
#print axioms Ray.radius_interval
end Helmholtz.Concentration.P1S5Geometry
end

/-! Paper 3219–3229. Work with the infimum over C¹ disk paths used
in the simple-metric comparison. A whole-plane minimizer stays inside
every centered disk containing the two endpoints. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

variable {n : Medium} {e B : ℝ}

theorem speed_global {γ : Arc} (h : Differentiable ℝ γ) {s : ℝ} (hs : s ∈ seg) :
    spd γ s = ‖deriv γ s‖ := by
  unfold spd
  rw [(h s).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]

theorem Ray.optical_speed (g : Ray n) {t : ℝ} (ht : t ∈ seg) :
    Real.sqrt (n (g.x t)) * spd g.x t = g.len := by
  rw [speed_global g.pos_diff ht,(g.hx t).deriv,g.speed]

theorem Ray.optical_length (g : Ray n) : length n g.x = g.len := by
  unfold length
  calc
    _ = ∫ _ in (0:ℝ)..1, g.len := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
      exact g.optical_speed ht
    _ = _ := by simp

theorem Ray.disk_path (g : Ray n) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hf : flatHalf n) (hz : ‖g.x 0‖ ≤ B) (hw : ‖g.x 1‖ ≤ B) :
    Admissible B (g.x 0) (g.x 1) g.x := by
  refine ⟨g.regular.contDiffOn,rfl,rfl,?_⟩
  intro t ht
  rw [disk,mem_closedBall,dist_zero_right]
  exact g.radius_interval hn he hf hz hw zero_le_one ht

theorem Ray.disk_upper (g : Ray n) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hf : flatHalf n) (hz : ‖g.x 0‖ ≤ B) (hw : ‖g.x 1‖ ≤ B) :
    distance B (g.x 0) (g.x 1) n ≤ g.len := by
  exact (competitor (g.disk_path hn he hf hz hw) n).trans_eq g.optical_length

theorem integral_below {f : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ t ∈ seg, |f t| ≤ K) :
    (∫ t in (0:ℝ)..1, f t) ≤ K := by
  have hi : ‖∫ t in (0:ℝ)..1, f t‖ ≤ K * |(1:ℝ)-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    rw [Real.norm_eq_abs]
    exact hb t ⟨ht.1.le,ht.2⟩
  simpa only [sub_zero,abs_one,mul_one] using (le_trans (le_abs_self _) hi)

theorem segment_length (hn : closeTwo n e) (he : e ≤ 1/2)
    (z w : Plane) :
    length n (fun t ↦ z + t • (w-z)) ≤ 2*‖w-z‖ := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ z+t • (w-z)) (w-z) s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const (w-z)).const_add z
  apply integral_below (by positivity)
  intro t ht
  rw [speed_global (fun s ↦ (hd s).differentiableAt) ht,(hd t).deriv,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hn.sqrt_range he _).2 (norm_nonneg _)

#print axioms speed_global
#print axioms Ray.optical_speed
#print axioms Ray.optical_length
#print axioms Ray.disk_path
#print axioms Ray.disk_upper
#print axioms integral_below
#print axioms segment_length
end Helmholtz.Concentration.P1S5Geometry
end

/-! Lemma 5.9. Put endpoints on the observation circle. All subsequent
bounds also hold for coincident endpoints. A ray through the core will
necessarily have distinct endpoints. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

variable {n : Medium} {e B : ℝ}

structure Minimizer (n : Medium) (B : ℝ) extends Ray n where
  first : ‖x 0‖ = B
  last : ‖x 1‖ = B
  realizes : distance B (x 0) (x 1) n = len
  length_le : len ≤ 4*B

theorem minimizing_ray (hB : WholePlaneMinima) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hf : flatHalf n) {z w : Plane} (hz : ‖z‖ = B) (hw : ‖w‖ = B) :
    ∃ g : Minimizer n B, g.x 0 = z ∧ g.x 1 = w := by
  obtain ⟨g,hz',hw',hm⟩ := hB n hn.1 ⟨1/2,by norm_num,fun x ↦ (hn.range he x).1⟩ z w
  have hpath := g.disk_path hn he hf (B:=B) (by rw [hz',hz]) (by rw [hw',hw])
  have hreal : distance B (g.x 0) (g.x 1) n = g.len := by
    apply le_antisymm ((competitor hpath n).trans_eq g.optical_length)
    unfold distance
    apply le_csInf
    · exact ⟨_,g.x,hpath,rfl⟩
    rintro L ⟨γ,hγ,rfl⟩
    exact hm γ hγ.1 (hγ.2.1.trans hz') (hγ.2.2.1.trans hw')
  have hlen : g.len ≤ 4*B := by
    have h := hm (fun t ↦ z + t • (w-z)) (by fun_prop) (by simp) (by simp)
    refine (h.trans (segment_length hn he z w)).trans ?_
    linarith [norm_sub_le w z]
  exact ⟨⟨g,by rw [hz',hz],by rw [hw',hw],hreal,hlen⟩,hz',hw'⟩

theorem Minimizer.speed_cap (g : Minimizer n B) (hn : closeTwo n e) (he : e ≤ 1/2)
    (t : ℝ) : ‖g.v t‖ ≤ 8*B := by
  have h := mul_le_mul_of_nonneg_right (hn.sqrt_range he (g.x t)).1 (norm_nonneg (g.v t))
  rw [g.speed] at h
  linarith [g.length_le]

theorem Minimizer.speed_reparam (g : Minimizer n B) (hn : closeTwo n e)
    (he : e ≤ 1/2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (u : ℝ) : ‖(g.toRay.reparam s t).v u‖ ≤ 8*B := by
  change ‖(t-s) • g.v (s+(t-s)*u)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (g.speed_cap hn he _)

#print axioms minimizing_ray
#print axioms Minimizer.speed_cap
#print axioms Minimizer.speed_reparam
end Helmholtz.Concentration.P1S5Geometry
end
