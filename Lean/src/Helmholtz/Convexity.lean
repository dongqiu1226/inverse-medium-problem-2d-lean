import Helmholtz.Data
import Helmholtz.FlowUniqueness
import Helmholtz.Geodesics
import Helmholtz.TraceWeight

/-!
Lemma 2.1. Concrete conformal-coordinate equations and the uniform
positive Hessian condition in the C¹ topology. Appendix A is still open
at the curve-shortening construction and the graph trace estimate.
-/
noncomputable section
open Set Filter Helmholtz.Data
open scoped Topology ContDiff

namespace Helmholtz.Convexity

/-- Γ(v,v) for g = n dx². -/
def accelerationTerm (n : Medium) (x v : Plane) : Plane :=
  ((fderiv ℝ n.n x v) / n.n x) • v -
    (‖v‖ ^ 2 / (2 * n.n x)) • gradient n.n x

def hessian (n : Medium) (φ : Plane → ℝ) (x v : Plane) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ φ y v) x v -
    fderiv ℝ φ x (accelerationTerm n x v)

def solution (n : Medium) (x v : Plane) (z : ℝ → Plane × Plane) : Prop :=
  z 0 = (x,v) ∧ ∀ t, HasDerivAt z ((z t).2, -accelerationTerm n (z t).1 (z t).2) t

/-- Components of the geodesic ODE in position and velocity coordinates. -/
theorem components {n : Medium} {x v : Plane} {z : ℝ → Plane × Plane}
    (hz : solution n x v z) (t : ℝ) :
    HasDerivAt (fun s => (z s).1) (z t).2 t ∧
    HasDerivAt (fun s => (z s).2) (-accelerationTerm n (z t).1 (z t).2) t :=
  ⟨(ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt t (hz.2 t),
    (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt t (hz.2 t)⟩

/-- The derivative of n along the path cancels the velocity derivative.
Only one derivative of n is used. -/
theorem energy_cancellation (n : Medium) (x v : Plane) :
    fderiv ℝ n.n x v * ‖v‖ ^ 2 +
      n.n x * (2 * inner ℝ v (-accelerationTerm n x v)) = 0 := by
  have h := (n.pos x).ne'
  rw [inner_neg_right, accelerationTerm, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (gradient n.n x) v,
    inner_gradient_left]
  field_simp
  <;> ring

theorem metric_speed {n : Medium} {x v : Plane} {z : ℝ → Plane × Plane}
    (hn : Differentiable ℝ n.n) (hz : solution n x v z) (t : ℝ) :
    n.n (z t).1 * ‖(z t).2‖ ^ 2 = n.n x * ‖v‖ ^ 2 := by
  let f (s : ℝ) := n.n (z s).1 * ‖(z s).2‖ ^ 2
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    obtain ⟨hp, hv⟩ := components hz s
    have hx := (hn (z s).1).hasFDerivAt.comp_hasDerivAt s hp
    have he := hx.mul hv.norm_sq
    change HasDerivAt f (fderiv ℝ n.n (z s).1 (z s).2 * ‖(z s).2‖ ^ 2 +
      n.n (z s).1 * (2 * inner ℝ (z s).2 (-accelerationTerm n (z s).1 (z s).2))) s at he
    rw [energy_cancellation] at he
    exact he
  have h := is_const_of_deriv_eq_zero (f := f) (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [f, hz.1] using h

/-- The zero initial velocity case needs no graph trace argument. -/
theorem stationary {n : Medium} {x : Plane} (hn : Differentiable ℝ n.n) :
    ∃! z : ℝ → Plane × Plane, solution n x 0 z := by
  refine ⟨fun _ => (x, 0), ⟨rfl, ?_⟩, ?_⟩
  · intro t
    simpa [accelerationTerm] using! (hasDerivAt_const t (x, (0 : Plane)))
  · intro z hz
    have hv (s : ℝ) : (z s).2 = 0 := by
      have he := metric_speed hn hz s
      rw [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp he).resolve_left (n.pos _).ne'))
    have hd (s : ℝ) : HasDerivAt z 0 s := by
      simpa [hv, accelerationTerm] using! hz.2 s
    funext t
    exact (is_const_of_deriv_eq_zero (f := z) (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0).trans hz.1

/-- Only two derivatives are needed to differentiate the transported
covector. This spelling avoids arithmetic with the smoothness symbol. -/
theorem differential_c1 {φ : Plane → ℝ} {x : Plane} (hφ : ContDiffAt ℝ ∞ φ x) :
    ContDiffAt ℝ 1 (fderiv ℝ φ) x := by
  apply ContDiffAt.fderiv_right_succ
  simpa only [Nat.cast_add, Nat.cast_one] using (contDiffAt_infty.mp hφ (1+1))

#print axioms differential_c1

set_option maxHeartbeats 1000000 in
/-- Second derivative along the actual conformal geodesic, including the
connection term. The velocity in the first term of hessian is held fixed. -/
theorem along_curve {n : Medium} {x v : Plane} {z : ℝ → Plane × Plane}
    {φ : Plane → ℝ} (hz : solution n x v z) (t : ℝ)
    (hφ : ContDiffAt ℝ ∞ φ (z t).1) :
    HasDerivAt (fun s => φ (z s).1) (fderiv ℝ φ (z t).1 (z t).2) t ∧
    HasDerivAt (fun s => fderiv ℝ φ (z s).1 (z s).2)
      (hessian n φ (z t).1 (z t).2) t := by
  obtain ⟨hp, hv⟩ := components hz t
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) (z t).1 :=
    (differential_c1 hφ).differentiableAt_one
  refine ⟨(hφ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hp, ?_⟩
  have h := (hd.hasFDerivAt.comp_hasDerivAt t hp).clm_apply hv
  have hh := (hd.hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (z t).2 (z t).1)).fderiv
  unfold hessian
  rw [hh]
  simpa only [Function.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply, map_neg, sub_eq_add_neg] using h

/-- Formula (separation) follows from the ODE and the tensor estimate,
with the initial energy normalization used in the paper. -/
theorem separation {n : Medium} {x v : Plane} {z : ℝ → Plane × Plane}
    {φ : Plane → ℝ} {t R c E : ℝ} (hn : Differentiable ℝ n.n)
    (hz : solution n x v z) (ht : 0 ≤ t) (he : n.n x * ‖v‖ ^ 2 = 4 * E)
    (hstay : ∀ s ∈ Icc (-t) t, (z s).1 ∈ Metric.closedBall (0 : Plane) R)
    (hφ : ∀ y ∈ Metric.closedBall (0 : Plane) R, ContDiffAt ℝ ∞ φ y)
    (hl : ∀ y ∈ Metric.closedBall (0 : Plane) R, ∀ u : Plane,
      c * n.n y * ‖u‖ ^ 2 ≤ hessian n φ y u)
    (hmeet : (z (-t)).1 = (z t).1) :
    2 * c * E * t ^ 2 ≤ φ (z t).1 - φ x := by
  have hh (s : ℝ) (hs : s ∈ Icc (-t) t) := along_curve hz s (hφ _ (hstay s hs))
  have hw (s : ℝ) (hs : s ∈ Icc (-t) t) :
      4 * c * E ≤ hessian n φ (z s).1 (z s).2 := by
    have h := hl _ (hstay s hs) (z s).2
    rw [mul_assoc, metric_speed hn hz s, he] at h
    linarith only [h]
  have h := Geodesics.equal_endpoint_separation (f := fun s => φ (z s).1)
    (v := fun s => fderiv ℝ φ (z s).1 (z s).2)
    (w := fun s => hessian n φ (z s).1 (z s).2)
    ht (fun s hs => (hh s hs).1) (fun s hs => (hh s hs).2) hw (congrArg φ hmeet)
  simpa only [hz.1] using h

#print axioms components
#print axioms energy_cancellation
#print axioms metric_speed
#print axioms stationary
#print axioms along_curve
#print axioms separation

def close (a b : Medium) (δ : ℝ) : Prop :=
  ContDiff ℝ 1 a.n ∧ ContDiff ℝ 1 b.n ∧
  ∀ x, |a.n x - b.n x| + ‖fderiv ℝ a.n x - fderiv ℝ b.n x‖ < δ

def uniformHessian (a : Medium) (R : ℝ) : Prop :=
  ∃ φ : Plane → ℝ, (∀ x ∈ Metric.closedBall (0 : Plane) R, ContDiffAt ℝ ∞ φ x) ∧
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ b : Medium, close a b δ →
      ∀ x ∈ Metric.closedBall (0 : Plane) R, ∀ v : Plane,
        c * b.n x * ‖v‖ ^ 2 ≤ hessian b φ x v

/-- The Hessian at x depends on the value and first derivative of the
metric coefficient at x, without differentiating this derivative. -/
def jetHessian (φ : Plane → ℝ) (x v : Plane) (r : ℝ) (L : Plane →L[ℝ] ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) x v v -
    fderiv ℝ φ x ((L v / r) • v -
      (‖v‖ ^ 2 / (2 * r)) • (InnerProductSpace.toDual ℝ Plane).symm L)

theorem jet_eq (b : Medium) {φ : Plane → ℝ} {x : Plane}
    (hφ : ContDiffAt ℝ ∞ φ x) (v : Plane) :
    jetHessian φ x v (b.n x) (fderiv ℝ b.n x) = hessian b φ x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (differential_c1 hφ).differentiableAt_one
  have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)).fderiv
  unfold hessian
  rw [h]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  <;> rfl

theorem jet_smul (φ : Plane → ℝ) (x v : Plane) (r : ℝ)
    (L : Plane →L[ℝ] ℝ) (s : ℝ) :
    jetHessian φ x (s • v) r L = s ^ 2 * jetHessian φ x v r L := by
  simp only [jetHessian, map_sub, map_smul, ContinuousLinearMap.smul_apply, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  ring

abbrev JetPerturbation := ℝ × ℝ × (Plane →L[ℝ] ℝ)

/-- The first coordinate of p is the proposed Hessian lower bound,
the other coordinates perturb n and its differential independently. -/
def margin (a : Medium) (φ : Plane → ℝ) (p : JetPerturbation) (z : Plane × Plane) : ℝ :=
  jetHessian φ z.1 z.2 (a.n z.1 + p.2.1) (fderiv ℝ a.n z.1 + p.2.2) -
    p.1 * (a.n z.1 + p.2.1)

theorem margin_cont {a : Medium} {φ : Plane → ℝ} {z : Plane × Plane}
    (ha : ContDiff ℝ 1 a.n) (hφ : ContDiffAt ℝ ∞ φ z.1) :
    ContinuousAt (fun q : JetPerturbation × Plane × Plane => margin a φ q.1 q.2)
      (0, z) := by
  let q₀ : JetPerturbation × Plane × Plane := (0,z)
  have hx : ContinuousAt (fun q : JetPerturbation × Plane × Plane => q.2.1) q₀ :=
    continuousAt_snd.fst
  have hv : ContinuousAt (fun q : JetPerturbation × Plane × Plane => q.2.2) q₀ :=
    continuousAt_snd.snd
  have hp : ContinuousAt (fun q : JetPerturbation × Plane × Plane => q.1) q₀ :=
    continuousAt_fst
  have hL := ((ha.continuous_fderiv one_ne_zero).continuousAt.comp hx).add hp.snd.snd
  have hn := (a.cont.continuousAt.comp hx).add hp.snd.fst
  have hgrad := (InnerProductSpace.toDual ℝ Plane).symm.continuous.continuousAt.comp hL
  have hd := (hφ.continuousAt_fderiv (by simp)).comp (x := q₀) (f := fun q => q.2.1) hx
  have hdd := ((differential_c1 hφ).continuousAt_fderiv one_ne_zero).comp (x := q₀) (f := fun q => q.2.1) hx
  have hn₀ : a.n q₀.2.1 + q₀.1.2.1 ≠ 0 := by simpa [q₀] using (a.pos z.1).ne'
  have hΓ := (((hL.clm_apply hv).div hn hn₀).smul hv).sub
    (((hv.norm.pow 2).div (continuousAt_const.mul hn)
      (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hn₀)).smul hgrad)
  exact (((hdd.clm_apply hv).clm_apply hv).sub (hd.clm_apply hΓ)).sub (hp.fst.mul hn)

/-- The last uniformity step of Appendix A. Perturb the first jet at
each point independently. In particular, the perturbed coefficient need
not equal one outside the unit disk or belong to the scattering class. -/
theorem local_neighbourhood {a : Medium} {φ : Plane → ℝ} {R : ℝ}
    (ha : ContDiff ℝ 1 a.n)
    (hφ : ∀ x ∈ Metric.closedBall (0 : Plane) R, ContDiffAt ℝ ∞ φ x)
    (hpos : ∀ x ∈ Metric.closedBall (0 : Plane) R, ∀ v : Plane,
      ‖v‖ = 1 → 0 < hessian a φ x v) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x ∈ Metric.closedBall (0 : Plane) R,
      ∀ (r : ℝ) (L : Plane →L[ℝ] ℝ),
        |a.n x - r| + ‖fderiv ℝ a.n x - L‖ < δ →
          ∀ v : Plane, c * r * ‖v‖^2 ≤ jetHessian φ x v r L := by
  let K := Metric.closedBall (0 : Plane) R ×ˢ Metric.sphere (0 : Plane) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have he : ∀ᶠ p : JetPerturbation in 𝓝 0, ∀ z ∈ K, 0 < margin a φ p z := by
    refine hK.eventually_forall_of_forall_eventually ?_
    intro z hz
    have hd := margin_cont (z := z) ha (hφ z.1 hz.1)
    have hv : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere] using hz.2
    have hm : 0 < margin a φ 0 z := by
      simpa [margin, jet_eq a (hφ z.1 hz.1)] using hpos z.1 hz.1 z.2 hv
    exact hd.tendsto.eventually (lt_mem_nhds hm)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ/2, δ, half_pos hδ, hδ, ?_⟩
  intro x hx r L h v
  let p : JetPerturbation := (δ/2, r - a.n x, L - fderiv ℝ a.n x)
  have hp : dist p 0 < δ := by
    have hr : |r - a.n x| < δ := by
      rw [abs_sub_comm]
      exact lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) h
    have hd : ‖L - fderiv ℝ a.n x‖ < δ := by
      rw [norm_sub_rev]
      exact lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) h
    simp only [p, dist_zero_right, Prod.norm_def,
      Real.norm_eq_abs, abs_of_pos (half_pos hδ), max_lt_iff]
    exact ⟨half_lt_self hδ, hr, hd⟩
  by_cases hzero : v = 0
  · simp [hzero, jetHessian]
  have hu : (x, NormedSpace.normalize v) ∈ K :=
    ⟨hx, by simpa [Metric.mem_sphere] using NormedSpace.norm_normalize hzero⟩
  have h := hb hp _ hu
  simp only [margin, p, show a.n x + (r - a.n x) = r by abel,
    show fderiv ℝ a.n x + (L - fderiv ℝ a.n x) = L by abel,
    sub_pos] at h
  have ht := mul_le_mul_of_nonneg_left h.le (sq_nonneg ‖v‖)
  rw [← jet_smul, NormedSpace.norm_smul_normalize, mul_comm (‖v‖ ^ 2)] at ht
  exact ht

/-- Apply the jet estimate to the original medium class. -/
theorem neighbourhood_of_positive {a : Medium} {φ : Plane → ℝ} {R : ℝ}
    (ha : ContDiff ℝ 1 a.n)
    (hφ : ∀ x ∈ Metric.closedBall (0 : Plane) R, ContDiffAt ℝ ∞ φ x)
    (hpos : ∀ x ∈ Metric.closedBall (0 : Plane) R, ∀ v : Plane,
      ‖v‖ = 1 → 0 < hessian a φ x v) : uniformHessian a R := by
  obtain ⟨c, δ, hc, hδ, h⟩ := local_neighbourhood ha hφ hpos
  refine ⟨φ, hφ, c, δ, hc, hδ, ?_⟩
  intro b hclose x hx v
  exact (h x hx (b.n x) (fderiv ℝ b.n x) (hclose.2.2 x) v).trans_eq (jet_eq b (hφ x hx) v)

#print axioms jet_eq
#print axioms jet_smul
#print axioms margin_cont
#print axioms local_neighbourhood
#print axioms neighbourhood_of_positive

/-- Explicit target for Lemma 2.1, relative to the C¹ closure A of the
coefficient class and its nontrapping subset. Flow is global in both directions. -/
def ConvexGoal (A : Set Medium) (nontrapping : Medium → Prop) : Prop :=
  (∀ n ∈ A, ContDiff ℝ 1 n.n) ∧
  (∀ n ∈ A, ∀ x v : Plane, ∃! z : ℝ → Plane × Plane, solution n x v z) ∧
  (∀ a ∈ A, ∀ x v : Plane, ∀ T ε : ℝ, 0 < T → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ A, close a b δ →
      ∀ y w : Plane, dist x y + dist v w < δ →
      ∀ u z, solution a x v u → solution b y w z →
      ∀ t : ℝ, |t| ≤ T → dist (u t) (z t) < ε) ∧
  (∀ a ∈ A, nontrapping a → ∀ R : ℝ, 1 < R → uniformHessian a R)

/-- The final step in turning uniqueness of subsequential limits into
continuous dependence on data, for any metric path space. -/
theorem from_subsequences {X : Type*} [MetricSpace X] {f : ℕ → X} {z : X}
    (h : ∀ s : ℕ → ℕ, StrictMono s →
      ∃ r : ℕ → ℕ, StrictMono r ∧ Tendsto (fun i => f (s (r i))) atTop (𝓝 z)) :
    Tendsto f atTop (𝓝 z) := by
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  obtain ⟨ε, hε⟩ := not_forall.mp hn
  have pos : 0 < ε := by
    by_contra hle
    exact hε (fun he => (hle he).elim)
  have bad : ∃ᶠ i in atTop, ε ≤ dist (f i) z := by
    rw [Filter.Frequently]
    simpa only [not_le] using (show ¬ ∀ᶠ i in atTop, dist (f i) z < ε from
      fun ev => hε (fun _ => ev))
  obtain ⟨s, hs, hfar⟩ := extraction_of_frequently_atTop bad
  obtain ⟨r, _, hr⟩ := h s hs
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp hr ε pos).exists
  exact (not_lt_of_ge (hfar (r i))) hi

#print axioms from_subsequences

end Helmholtz.Convexity
end
