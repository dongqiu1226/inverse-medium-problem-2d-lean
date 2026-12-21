import Helmholtz.ScaleIteration

/-!
Lemma 4.8 to Lemma 4.9. Class C local argument. The variables x and y
are ordered as output and input in the physical kernel. Each relevant
curve runs from x to y, including when the original flow is reversed.
All source line ranges around Lemma 4.8 await manuscript verification.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open Set Metric

theorem increase_of_derivative {f v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt f (v s) s)
    (hv : ∀ s ∈ Icc a b, 0 ≤ v s) : f a ≤ f b := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
  have hc : ContinuousOn f (Icc a b) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo a b) :=
    fun s hs => (hd s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
  obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope f h hc hdiff
  have hi := Ioo_subset_Icc_self hu
  simp only [slope_def_field, (hd u hi).deriv] at he
  have hpos := mul_nonneg (hv u hi) (sub_nonneg.mpr hab)
  rw [(eq_div_iff (sub_pos.mpr h).ne').mp he] at hpos
  exact sub_nonneg.mp hpos

/-- A loss in the initial velocity up to cτ/4 is allowed. This is the
scale at which the uniform angular aperture will be chosen. -/
theorem quadratic_escape {τ c t : ℝ} (hτ : 0 < τ) (hc : 0 < c) (ht : τ ≤ t)
    (f v a : ℝ → ℝ)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt f (v s) s)
    (hv : ∀ s ∈ Icc 0 t, HasDerivAt v (a s) s)
    (ha : ∀ s ∈ Icc 0 t, c ≤ a s)
    (h₀ : -(c*τ/4) ≤ v 0) : f 0 + c*τ^2/4 ≤ f t := by
  have ht' := hτ.trans_le ht
  have hvel (s : ℝ) (hs : s ∈ Icc 0 t) : v 0 + c*s ≤ v s := by
    have hder (u : ℝ) (hu : u ∈ Icc 0 s) :
        HasDerivAt (fun r => v r-c*r) (a u-c) u := by
      have hu' : u ∈ Icc 0 t := ⟨hu.1,hu.2.trans hs.2⟩
      have hd := (hv u hu').sub ((hasDerivAt_id' u).const_mul c)
      rw [mul_one] at hd
      exact hd
    have hi := increase_of_derivative hs.1 hder
      (fun u hu => sub_nonneg.mpr (ha u ⟨hu.1,hu.2.trans hs.2⟩))
    change v 0 - c*0 ≤ v s - c*s at hi
    linarith
  have hder (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun r => f r - v 0 * r - c*r^2/2)
        (v s - v 0 - c*s) s := by
    have hi := ((hf s hs).sub ((hasDerivAt_id' s).const_mul (v 0))).sub
      ((((hasDerivAt_id' s).pow 2).const_mul c).div_const 2)
    convert hi using 1 <;> first | rfl | ring
  have hstep := increase_of_derivative ht'.le hder (fun s hs => by linarith [hvel s hs])
  change f 0 - v 0 * 0 - c*0^2/2 ≤ f t - v 0 * t - c*t^2/2 at hstep
  have hv₀ := mul_le_mul_of_nonneg_right h₀ ht'.le
  have hcost : c*τ^2/4 ≤ -(c*τ/4)*t + c*t^2/2 := by
    have h := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr ht))
      (by positivity : 0 ≤ 2*t+τ)
    nlinarith only [h]
  nlinarith only [hstep,hv₀,hcost]

/-- First-order angular mismatch against a gradient of bounded norm.
The initial direction need only have a nearby nonnegative reference. -/
theorem velocity_tolerance {c τ D : ℝ} {g u w : Plane}
    (hg : ‖g‖ ≤ D) (href : 0 ≤ inner ℝ g u)
    (hclose : D*‖u-w‖ ≤ c*τ/4) : -(c*τ/4) ≤ inner ℝ g w := by
  have h := (real_inner_le_norm g (u-w)).trans
    ((mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans hclose)
  rw [inner_sub_right] at h
  linarith

variable {ι : Type*}

abbrev Triple (ι : Type*) := ι × (Plane × Plane)

def gain (w : ι → Plane → ℝ) (p : Triple ι) : ℝ :=
  w p.1 p.2.2 - w p.1 p.2.1

/-- The velocity of w along the curve is obtained by the chain rule
applied to the physical-space gradient. Only information on the actual
curve segment is needed. -/
theorem trajectory_gain {i : ι} {x y : Plane} (w : ι → Plane → ℝ)
    {τ c t D : ℝ} (hτ : 0 < τ) (hc : 0 < c) (ht : τ ≤ t)
    (r q g : ℝ → Plane) (a : ℝ → ℝ) (u : Plane)
    (hstart : r 0 = x) (hend : r t = y)
    (hr : ∀ s ∈ Icc 0 t, HasDerivAt r (q s) s)
    (hw : ∀ s ∈ Icc 0 t, HasFDerivAt (w i) (innerSL ℝ (g s)) (r s))
    (hv : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun z => inner ℝ (g z) (q z)) (a s) s)
    (ha : ∀ s ∈ Icc 0 t, c ≤ a s)
    (hg : ‖g 0‖ ≤ D) (href : 0 ≤ inner ℝ (g 0) u)
    (hclose : D*‖u-q 0‖ ≤ c*τ/4) :
    c*τ^2/4 ≤ gain w (i,x,y) := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun t => w i (r t)) (inner ℝ (g s) (q s)) s :=
    (hw s hs).comp_hasDerivAt s (hr s hs)
  have h := quadratic_escape hτ hc ht _ _ _ hd hv ha
    (velocity_tolerance hg href hclose)
  change w i (r 0) + c*τ^2/4 ≤ w i (r t) at h
  rw [hstart,hend] at h
  change c*τ^2/4 ≤ w i y - w i x
  linarith


def conformalAcceleration (m : ℝ) (dm q : Plane) : Plane :=
  (‖q‖^2/(2*m)) • dm - (inner ℝ dm q / m) • q

/-- The conformal geodesic equation and the ordinary Hessian of w
give its second derivative along the path. This version avoids assuming
a time derivative estimate for an already propagated operator. -/
theorem conformal_trajectory {i : ι} {x y : Plane} (w : ι → Plane → ℝ)
    {τ c t D : ℝ} (hτ : 0 < τ) (hc : 0 < c) (ht : τ ≤ t)
    (r q : ℝ → Plane) (m : Plane → ℝ) (dm g : Plane → Plane)
    (H : Plane → Plane →L[ℝ] Plane) (u : Plane)
    (hstart : r 0 = x) (hend : r t = y)
    (hpos : ∀ s ∈ Icc 0 t, 0 < m (r s))
    (hr : ∀ s ∈ Icc 0 t, HasDerivAt r (q s) s)
    (hq : ∀ s ∈ Icc 0 t, HasDerivAt q
      (conformalAcceleration (m (r s)) (dm (r s)) (q s)) s)
    (hw : ∀ s ∈ Icc 0 t, HasFDerivAt (w i) (innerSL ℝ (g (r s))) (r s))
    (hh : ∀ s ∈ Icc 0 t, HasFDerivAt g (H (r s)) (r s))
    (convex : ∀ s ∈ Icc 0 t, 0 < m (r s) →
      c ≤ inner ℝ (H (r s) (q s)) (q s) +
        inner ℝ (g (r s)) (conformalAcceleration (m (r s)) (dm (r s)) (q s)))
    (hg : ‖g x‖ ≤ D) (href : 0 ≤ inner ℝ (g x) u)
    (hclose : D*‖u-q 0‖ ≤ c*τ/4) :
    c*τ^2/4 ≤ gain w (i,x,y) := by
  let a := fun s => inner ℝ (H (r s) (q s)) (q s) +
    inner ℝ (g (r s)) (conformalAcceleration (m (r s)) (dm (r s)) (q s))
  refine trajectory_gain w hτ hc ht r q (g ∘ r) a u hstart hend hr hw
    ?_ ?_ ?_ ?_ hclose
  · intro s hs
    unfold a
    rw [add_comm]
    exact ((hh s hs).comp_hasDerivAt s (hr s hs)).inner ℝ (hq s hs)
  · intro s hs
    exact convex s hs (hpos s hs)
  · simpa only [Function.comp_apply,hstart] using hg
  · simpa only [Function.comp_apply,hstart] using href

variable [PseudoMetricSpace ι]

theorem compact_buffer {X : Type*} [PseudoMetricSpace X]
    {K V : Set X} (hk : IsCompact K) (hV : IsOpen V) (hkv : K ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y : X, dist y x < δ → y ∈ V := by
  classical
  by_cases hn : K.Nonempty
  · have hb (x : K) : ∃ r : ℝ, 0 < r ∧ ball x.val (2*r) ⊆ V := by
      obtain ⟨ρ,hρ,hsub⟩ := Metric.isOpen_iff.mp hV x.val (hkv x.property)
      refine ⟨ρ/2, by positivity, ?_⟩
      rwa [show (2:ℝ)*(ρ/2) = ρ by ring]
    choose r hr hsub using hb
    let B := fun x : K => ball x.val (r x)
    have hc : K ⊆ ⋃ x, B x := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
    obtain ⟨s,hs⟩ := hk.elim_finite_subcover B (fun _ => isOpen_ball) hc
    have hne : s.Nonempty := by
      obtain ⟨x,hx⟩ := hn
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨hjs,_⟩ := mem_iUnion.mp hj
      exact ⟨j,hjs⟩
    obtain ⟨j,_,hmin⟩ := Finset.exists_min_image s r hne
    refine ⟨r j,hr j,?_⟩
    intro x hx y hy
    obtain ⟨k,hk'⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hks,hxk⟩ := mem_iUnion.mp hk'
    apply hsub k
    apply mem_ball.mpr
    change dist x k.val < r k at hxk
    exact (dist_triangle y x k.val).trans_lt (by linarith only [hy, hmin k hks, hxk])
  · exact ⟨1, zero_lt_one, fun x hx => (hn ⟨x,hx⟩).elim⟩

/-- One radius for all parameters, all branches and both space variables.
No global Lipschitz modulus for the escape weight is required. -/
theorem graph_buffer {K : Set (Triple ι)} (hk : IsCompact K)
    {w : ι → Plane → ℝ} (hw : Continuous (Function.uncurry w))
    {γ : ℝ} (hγ : 0 < γ) (hgain : ∀ p ∈ K, 4*γ ≤ gain w p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i x y, w i y < w i x + 2*γ →
      ∀ p ∈ K, δ ≤ dist (i,x,y) p := by
  have h₁ : Continuous (fun p : Triple ι => w p.1 p.2.1) :=
    hw.comp (continuous_fst.prodMk continuous_snd.fst)
  have h₂ : Continuous (fun p : Triple ι => w p.1 p.2.2) :=
    hw.comp (continuous_fst.prodMk continuous_snd.snd)
  have ho : IsOpen {p : Triple ι | 2*γ < gain w p} :=
    isOpen_lt continuous_const (h₂.sub h₁)
  obtain ⟨δ,hδ,hbuf⟩ := compact_buffer hk ho (by
    intro p hp
    change 2*γ < gain w p
    linarith only [hγ,hgain p hp])
  refine ⟨δ,hδ,?_⟩
  intro i x y hlo p hp
  by_contra! he
  have h := hbuf p hp (i,x,y) he
  change 2*γ < w i y - w i x at h
  linarith

#print axioms increase_of_derivative
#print axioms quadratic_escape
#print axioms velocity_tolerance
#print axioms trajectory_gain
#print axioms conformal_trajectory
#print axioms compact_buffer
#print axioms graph_buffer

end Helmholtz.Nontrapping.EscapeGraph
end
