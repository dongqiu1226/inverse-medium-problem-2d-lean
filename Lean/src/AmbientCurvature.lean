import StableLayers

/-!
Appendix A. Gaussian curvature of a smooth approximant is bounded
below using the same C¹,¹ constant as for the limiting coefficient.
Only the two pure coordinate derivatives of log m at the point are
needed. No third derivative or common C² modulus of continuity enters.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding

variable {m : Fn} {C : ℝ}

theorem derivative_upper {f : ℝ → ℝ} (hl : ∀ s t : ℝ, |f s-f t| ≤ C*|s-t|)
    {x v : ℝ} (hd : HasDerivAt f v x) : v ≤ C := by
  have hs : Monotone (fun y => C*y - f y) := by
    intro a b hab
    have he := hl b a
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at he
    linarith [le_abs_self (f b-f a)]
  have hu := hs.deriv_nonneg (x := x)
  change 0 ≤ deriv ((fun y : ℝ => C * y) - f) x at hu
  rw [(((hasDerivAt_id' x).const_mul C).sub hd).deriv] at hu
  linarith

theorem logarithmic_second {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hp : ∀ y, 0 < g y) (hl : ∀ y z, |deriv g y - deriv g z| ≤ C*|y-z|)
    {x : ℝ} (hs : DifferentiableAt ℝ (deriv (fun y => Real.log (g y)/2)) x) :
    2*g x*deriv (deriv (fun y => Real.log (g y)/2)) x ≤ C := by
  let F := fun y => Real.log (g y)/2
  have he (y : ℝ) : deriv g y = 2*g y*deriv F y := by
    have h : HasDerivAt F (deriv g y / g y /2) y :=
      (((hg y).hasDerivAt).log (hp y).ne').div_const 2
    rw [h.deriv]
    have hp' := hp y
    field_simp
    <;> ring
  have hv := ((hg x).hasDerivAt.const_mul 2).mul hs.hasDerivAt
  have hw : HasDerivAt (deriv g)
      (2*deriv g x*deriv F x + 2*g x*deriv (deriv F) x) x := by
    exact hv.congr_of_eventuallyEq (Eventually.of_forall he)
  have hm := derivative_upper hl hw
  rw [he x] at hm
  change 2*g x*deriv (deriv F) x ≤ C
  nlinarith [mul_nonneg (hp x).le (sq_nonneg (deriv F x))]

theorem axis_second (hm : Coefficient m C) (γ : ℝ → Plane) (e : Plane)
    (he : ‖e‖ = 1) (hd : ∀ x, HasDerivAt γ e x)
    (hl : ∀ x y, ‖γ x-γ y‖ = |x-y|) {s : ℝ}
    (hs : DifferentiableAt ℝ (deriv (fun y => Real.log (m (γ y))/2)) s) :
    2*m (γ s) * deriv (deriv (fun y => Real.log (m (γ y))/2)) s ≤ C := by
  have hv (x) : HasDerivAt (fun t => m (γ t)) (fderiv ℝ m (γ x) e) x :=
    (hm.diff _).hasFDerivAt.comp_hasDerivAt x (hd x)
  refine logarithmic_second (g := fun t => m (γ t)) (fun x => (hv x).differentiableAt)
    (fun x => hm.pos _) ?_ hs
  intro x y
  rw [(hv x).deriv,(hv y).deriv,← ContinuousLinearMap.sub_apply,← Real.norm_eq_abs]
  refine ((fderiv ℝ m (γ x)-fderiv ℝ m (γ y)).le_opNorm e).trans ?_
  rw [he,mul_one,← hl]
  exact hm.lip _ _

theorem laplace_log (hm : Coefficient m C) {x y : ℝ} (h : Twice (logFactor m) x y) :
    m (pair x y)*(T (T (logFactor m)) x y + U (U (logFactor m)) x y) ≤ C := by
  have hx : 2*m (pair x y)*T (T (logFactor m)) x y ≤ C := by
    refine axis_second hm (fun t => pair t y) (basis 0) (basis_norm _) ?_ ?_
      h.first.first.differentiableAt
    · intro t
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (basis 0)).add_const
        (y • basis 1)
    · intro a b
      rw [show pair a y-pair b y = (a-b) • basis 0 by unfold pair; rw [sub_smul]; abel,
        norm_smul,basis_norm,mul_one,Real.norm_eq_abs]
  have hy : 2*m (pair x y)*U (U (logFactor m)) x y ≤ C := by
    refine axis_second hm (fun t => pair x t) (basis 1) (basis_norm _) ?_ ?_
      h.second.second.differentiableAt
    · intro t
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (basis 1)).const_add
        (x • basis 0)
    · intro a b
      rw [show pair x a-pair x b = (a-b) • basis 1 by unfold pair; rw [sub_smul]; abel,
        norm_smul,basis_norm,mul_one,Real.norm_eq_abs]
  linarith

theorem gaussian_lower (hm : Coefficient m C) {P : ℝ → ℝ} {X : Family}
    {a k θ : Scalar} {t u : ℝ} (h : Moving (chart m P X θ) (width P) a k t u) :
    -(C^3) ≤ (chart m P X θ).gaussian t u := by
  let z := X t (P t*u)
  have hc := hm.cp
  have hp := hm.pos z
  have hl := laplace_log hm h.metric
  simp only [chart,proj_eval,material,pair_coordinates] at hl
  rw [Chart.gaussian,actual_scale hm]
  simp only [Chart.eval,chart,proj_eval,material]
  have hv := (div_le_iff₀ hp).mp (hm.inv z)
  have hw := pow_le_pow_left₀ zero_le_one hv 2
  have hd : C ≤ C^3*m z^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hw hc.le]
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ hp
  dsimp only [z] at hp hd ⊢
  linarith

theorem Slab.ambient_lower {P : ℝ → ℝ} {X : Family} {a k K : Scalar} {L : ℝ}
    (h : Slab m P X L a k K) (hm : Coefficient m C) {z : ℝ × ℝ}
    (hz : z ∈ Shortening.cylinder L) (ht : 0 < z.1) : -(C^3) ≤ K z.1 z.2 := by
  obtain ⟨θ,hθ,hK⟩ := h.charts z.1 ⟨ht,hz.1.2⟩ z.2
  rw [← hK]
  exact gaussian_lower hm hθ.here

theorem Slab.gaussian_bound {P : ℝ → ℝ} {X : Family} {a k K : Scalar} {L : ℝ}
    (h : Slab m P X L a k K) (hm : Coefficient m C) (hL : 0 < L) :
    ∀ z ∈ Shortening.cylinder L, -(C^3) ≤ K z.1 z.2 := by
  intro z hz
  rcases hz.1.1.eq_or_lt with ht | ht
  · rw [← ht]
    by_contra! hh
    have hk : Continuous (fun s => K s z.2) := h.ambient.comp
      (continuous_id.prodMk continuous_const)
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hk.continuousAt (Iio_mem_nhds hh))
    let s := min (r/2) L
    have hp : 0 < s := lt_min (by positivity) hL
    have hs : s ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hp]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hs' : K s z.2 < -(C^3) := hb hs
    exact (not_lt.mpr (h.ambient_lower hm (z := (s,z.2))
      ⟨⟨hp.le,min_le_right _ _⟩,hz.2⟩ hp)) hs'
  · exact h.ambient_lower hm hz ht

/-- Only the initial curvature and half-length bounds are supplied
to the geometric flow. The common ambient bound is derived above. -/
theorem initial_control {D : Domains} {p : Plane} {R E L c : ℝ}
    {P : ℝ → ℝ} {X q : Family} (hm : Coefficient m C)
    (h : SmoothFlow m D p R E P X q) (hP : ContinuousOn P (Ico 0 E))
    (h₀ : 0 ≤ P 0 ∧ P 0 ≤ L)
    (hi : ∀ t ∈ Ioo 0 E, ∃ a k K, Slab m P X t a k K ∧
      ∀ y ∈ Icc 0 1, c ≤ k 0 y) :
    ControlledFlow m D p R E P X q L (C^3) c := by
  refine ⟨h.nested,h.trace,h.smooth,h.motion,hP,h₀,?_⟩
  intro t ht
  obtain ⟨a,k,K,hg,hk⟩ := hi t ht
  exact ⟨a,k,K,hg,hk,hg.gaussian_bound hm ht.1⟩

#print axioms derivative_upper
#print axioms logarithmic_second
#print axioms axis_second
#print axioms laplace_log
#print axioms gaussian_lower
#print axioms Slab.ambient_lower
#print axioms Slab.gaussian_bound
#print axioms initial_control

end Helmholtz.Concentration.Shortening.Rounding
end
