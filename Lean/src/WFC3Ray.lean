import InxRayBounds

/-! TeX 2203–2207 and 2249. Optical unit-speed and Hamiltonian time
are both allowed. The virial estimate controls *all* visits to B₁.
A projection onto the initial momentum gives a global inverse Lipschitz bound. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Helmholtz.Instability.Strip
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On energy zero take v = 2 for the Hamiltonian |p|² - n and
v = 1/n for the unit optical speed of the metric n dx². -/
structure Optical (n : E → ℝ) (x p q : ℝ → E) (v : ℝ → ℝ) : Prop where
  time : ∀ t, 1 ≤ v t ∧ v t ≤ 2
  energy : ∀ t, ‖p t‖ ^ 2 = n (x t)
  velocity : ∀ t, HasDerivAt x (v t • p t) t
  force : ∀ t, HasDerivAt p (q t) t
  pairing : ∀ t z, inner ℝ z (q t) = (v t / 2) * fderiv ℝ n (x t) z

structure WeakLens (n : E → ℝ) : Prop where
  range : ∀ z, 1/2 ≤ n z ∧ n z ≤ 1
  radial : ∀ z, 1 ≤ 2*n z + fderiv ℝ n z z
  small : ∀ z, ‖fderiv ℝ n z‖ ≤ 1/32
  exterior : ∀ z, 1/2 < ‖z‖ → n z = 1

variable {n : E → ℝ} {x p q : ℝ → E} {v : ℝ → ℝ}

theorem Optical.momentum (h : Optical n x p q v) (hn : WeakLens n) (t : ℝ) :
    ‖p t‖ ≤ 1 := by
  nlinarith [h.energy t,(hn.range (x t)).2]

theorem Optical.dwell (h : Optical n x p q v) (hn : WeakLens n) {s t : ℝ}
    (hs : ‖x s‖ ≤ 1) (ht : ‖x t‖ ≤ 1) : |t-s| ≤ 4 := by
  let f (u : ℝ) := inner ℝ (x u) (p u)
  have hd (u : ℝ) : HasDerivAt f
      (inner ℝ (x u) (q u) + inner ℝ (v u • p u) (p u)) u :=
    (h.velocity u).inner ℝ (h.force u)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have bound (u : ℝ) (hu : ‖x u‖ ≤ 1) : |f u| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (h.momentum hn u)).trans hu)
  have step (a b : ℝ) (ha : ‖x a‖ ≤ 1) (hb : ‖x b‖ ≤ 1) (hab : a ≤ b) :
      b-a ≤ 4 := by
    have hl := derivative_lower (C := 1/2) hab hc.continuousOn (by
      intro u _
      refine ⟨_,hd u,?_⟩
      rw [h.pairing,real_inner_smul_left,real_inner_self_eq_norm_sq,h.energy]
      nlinarith [mul_le_mul_of_nonneg_left (hn.radial (x u))
        (zero_le_one.trans (h.time u).1),(h.time u).1])
    linarith [(abs_le.mp (bound a ha)).1,(abs_le.mp (bound b hb)).2]
  rcases le_total s t with he | he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact step _ _ hs ht he
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
    exact step _ _ ht hs he

theorem Optical.projected (h : Optical n x p q v) (hn : WeakLens n) (t : ℝ) :
    1/4 ≤ inner ℝ (p 0) (p t) := by
  let d := p 0
  have hu : ‖d‖ ≤ 1 := h.momentum hn 0
  have hd (u : ℝ) : HasDerivAt (fun a => inner ℝ d (p a)) (inner ℝ d (q u)) u := by
    simpa only [inner_zero_left,add_zero] using
      (hasDerivAt_const u d).inner ℝ (h.force u)
  have hb (u : ℝ) : |inner ℝ d (q u)| ≤ 1/32 := by
    rw [h.pairing,abs_mul,abs_of_nonneg (by linarith [(h.time u).1] : 0 ≤ v u / 2)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(h.time u).2])).trans ?_
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ n (x u)).le_opNorm d).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hu).trans (hn.small _))
  have inside (u : ℝ) (he : inner ℝ d (q u) ≠ 0) : ‖x u‖ ≤ 1 := by
    by_contra! hlarge
    have heq : n =ᶠ[𝓝 (x u)] (fun _ => 1) := by
      filter_upwards [continuous_norm.continuousAt.eventually
        (lt_mem_nhds (by linarith : 1/2 < ‖x u‖))] with y hy
      exact hn.exterior y hy
    apply he
    rw [h.pairing,((hasFDerivAt_const (1:ℝ) (x u)).congr_of_eventuallyEq heq).fderiv]
    simp
  have hh := variation hd hb (fun a b ha hb => h.dwell hn (inside a ha) (inside b hb)) t 0
  change |inner ℝ (p 0) (p t) - inner ℝ (p 0) (p 0)| ≤ 1/4 at hh
  rw [real_inner_self_eq_norm_sq,h.energy] at hh
  linarith [(abs_le.mp hh).1,(hn.range (x 0)).1]

theorem Optical.embedding_escape (h : Optical n x p q v) (hn : WeakLens n) :
    Topology.IsEmbedding x ∧ (‖x 0‖ ≤ 1 → ∀ t : ℝ, 5 ≤ |t| → 1 < ‖x t‖) := by
  have hc : Continuous x :=
    continuous_iff_continuousAt.mpr fun u => (h.velocity u).continuousAt
  have step (a b : ℝ) (hab : a ≤ b) : dist a b ≤ 4 * dist (x a) (x b) := by
    have hf : Continuous (fun u => inner ℝ (p 0) (x u)) := continuous_const.inner hc
    have hl := derivative_lower (C := 1/4) hab hf.continuousOn (by
      intro u _
      have he := (hasDerivAt_const u (p 0)).inner ℝ (h.velocity u)
      rw [inner_zero_left,add_zero,real_inner_smul_right] at he
      exact ⟨_,he,(h.projected hn u).trans (le_mul_of_one_le_left
        ((by norm_num : (0:ℝ) ≤ 1/4).trans (h.projected hn u)) (h.time u).1)⟩)
    change 1/4 * (b-a) ≤ inner ℝ (p 0) (x b) - inner ℝ (p 0) (x a) at hl
    rw [← inner_sub_right] at hl
    have hh := (real_inner_le_norm (p 0) (x b - x a)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (h.momentum hn 0))
    rw [dist_comm a b,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab),
      dist_comm (x a) (x b),dist_eq_norm]
    linarith
  have hi : AntilipschitzWith 4 x := by
    apply AntilipschitzWith.of_le_mul_dist
    intro a b
    norm_num only [NNReal.coe_ofNat]
    rcases le_total a b with he | he
    · exact step a b he
    rw [dist_comm,dist_comm (x a)]
    exact step b a he
  refine ⟨hi.isEmbedding hc,fun h₀ t ht => ?_⟩
  by_contra! he
  have hh := h.dwell hn h₀ he
  rw [sub_zero] at hh
  linarith

#print axioms Optical.momentum
#print axioms Optical.dwell
#print axioms Optical.projected
#print axioms Optical.embedding_escape
end Helmholtz.Instability.Strip
end
