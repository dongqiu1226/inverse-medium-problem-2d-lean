import P1S5OuterRay

/-!
Class C. Lemma 5.9, source/main.tex 3221–3231.
Isolated physical ray estimates adapted from OuMotion, OuCrossing, OuInnerChart.
The independent argument avoids the wave and field dependencies.
-/
/-! Paper 3221–3224. Mean-value estimates for the actual parametrized
paths. The displacement can be linearized around any velocity, not
only the initial one. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

variable {n : Medium} {e K V : ℝ}

theorem move_bound {f : Arc} {v : Arc} (h : ∀ t, HasDerivAt f (v t) t)
    (hb : ∀ t, ‖v t‖ ≤ K) (s t : ℝ) :
    ‖f s - f t‖ ≤ K * |s-t| := by
  have hd : Differentiable ℝ f := fun t ↦ (h t).differentiableAt
  have hf : ∀ u ∈ (univ : Set ℝ), ‖deriv f u‖ ≤ K := by
    intro u _
    rw [(h u).deriv]
    exact hb u
  simpa [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ hd u) hf (mem_univ t) (mem_univ s)

theorem move_bound_on {f : Arc} {v : Arc} (h : ∀ t, HasDerivAt f (v t) t)
    {I : Set ℝ} (hi : Convex ℝ I) (hb : ∀ t ∈ I, ‖v t‖ ≤ K)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖f s - f t‖ ≤ K * |s-t| := by
  have hf : ∀ u ∈ I, ‖deriv f u‖ ≤ K := by
    intro u hu
    rw [(h u).deriv]
    exact hb u hu
  simpa [Real.norm_eq_abs] using hi.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (h u).differentiableAt) hf ht hs

theorem affine_bound {f : Arc} {v : Arc} {w : Plane} (h : ∀ t, HasDerivAt f (v t) t)
    {I : Set ℝ} (hi : Convex ℝ I) (hb : ∀ t ∈ I, ‖v t-w‖ ≤ K)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖f s - f t - (s-t) • w‖ ≤ K * |s-t| := by
  have hd : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ f y - y • w) (v u-w) u := by
    intro u
    simpa [Pi.sub_def] using! (h u).sub ((hasDerivAt_id u).smul_const w)
  have h := move_bound_on hd hi hb hs ht
  rw [sub_smul,show f s - f t - (s • w - t • w) = (f s - s • w) - (f t - t • w)
    by abel]
  exact h

theorem Ray.accel_cap (g : Ray n) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hv : ∀ t, ‖g.v t‖ ≤ V) (t : ℝ) : ‖g.a t‖ ≤ 3*e*V^2 := by
  have h0 := hn.sign
  exact (euler_bound hn he (g.law t)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv t) 2) (by positivity))

theorem Ray.affine_error (g : Ray n) (hk : 0 ≤ K) (h : ∀ t, ‖g.a t‖ ≤ K)
    {u : ℝ} (hu : u ∈ seg) :
    ‖g.x u - g.x 0 - u • (g.x 1-g.x 0)‖ ≤ 2*K := by
  have hb (t : ℝ) (ht : t ∈ seg) : ‖g.v t-g.v 0‖ ≤ K := by
    have he := move_bound g.hv h t 0
    rw [sub_zero,abs_of_nonneg ht.1] at he
    exact he.trans (mul_le_of_le_one_right hk ht.2)
  have hs (t : ℝ) (ht : t ∈ seg) : ‖g.x t-g.x 0-t • g.v 0‖ ≤ K := by
    have he := affine_bound g.hx (convex_Icc (0:ℝ) 1) hb ht (left_mem_Icc.mpr zero_le_one)
    rw [sub_zero,abs_of_nonneg ht.1] at he
    exact he.trans (mul_le_of_le_one_right hk ht.2)
  have h1 := hs 1 (right_mem_Icc.mpr zero_le_one)
  rw [one_smul] at h1
  rw [show g.x u - g.x 0 - u • (g.x 1-g.x 0) =
      (g.x u-g.x 0-u • g.v 0)-u • (g.x 1-g.x 0-g.v 0) by rw [smul_sub u _ (g.v 0)]; abel]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1,two_mul]
  exact add_le_add (hs u hu) ((mul_le_of_le_one_left (norm_nonneg _) hu.2).trans h1)

#print axioms move_bound
#print axioms move_bound_on
#print axioms affine_bound
#print axioms Ray.accel_cap
#print axioms Ray.affine_error
end Helmholtz.Concentration.P1S5Geometry
end

/-! Lemma 5.9 line 3221. Find the first and last crossings by compactness.
A tangency or flat portion need not be excluded for this selection. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

variable {n : Medium} {B : ℝ}

structure Passage (g : Ray n) where
  s : ℝ
  t : ℝ
  c : ℝ
  left : 0 ≤ s
  enter : s < c
  exit : c < t
  right : t ≤ 1
  first : ‖g.x s‖ = 1/3
  last : ‖g.x t‖ = 1/3
  hits : ‖g.x c‖ < 1/6
  before : ∀ r ∈ Icc 0 s, 1/3 ≤ ‖g.x r‖
  after : ∀ r ∈ Icc t 1, 1/3 ≤ ‖g.x r‖

theorem crossing_times {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : 1/3 ≤ f 0) (h1 : 1/3 ≤ f 1) {c : ℝ} (hc : c ∈ seg) (hc' : f c < 1/6) :
    ∃ s t, 0 ≤ s ∧ s < c ∧ c < t ∧ t ≤ 1 ∧ f s = 1/3 ∧ f t = 1/3 ∧
      (∀ r ∈ Icc 0 s, 1/3 ≤ f r) ∧ (∀ r ∈ Icc t 1, 1/3 ≤ f r) := by
  have left (r : ℝ) (hr : 0 ≤ r) (hr' : f r ≤ 1/3) :
      ∃ u ∈ Icc 0 r, f u = 1/3 :=
    intermediate_value_Icc' hr hf.continuousOn ⟨hr',h0⟩
  have right (r : ℝ) (hr : r ≤ 1) (hr' : f r ≤ 1/3) :
      ∃ u ∈ Icc r 1, f u = 1/3 :=
    intermediate_value_Icc hr hf.continuousOn ⟨hr',h1⟩
  let Z := {r | f r = 1/3}
  have hz : IsClosed Z := isClosed_eq hf continuous_const
  obtain ⟨s₀,hs₀,hs₁⟩ := left c hc.1 (by linarith)
  obtain ⟨t₀,ht₀,ht₁⟩ := right c hc.2 (by linarith)
  obtain ⟨s,⟨hs,hse⟩,hl⟩ := (isCompact_Icc.inter_right hz).exists_isLeast
    (show (Icc 0 c ∩ Z).Nonempty from ⟨s₀,hs₀,hs₁⟩)
  obtain ⟨t,⟨ht,hte⟩,hu⟩ := (isCompact_Icc.inter_right hz).exists_isGreatest
    (show (Icc c 1 ∩ Z).Nonempty from ⟨t₀,ht₀,ht₁⟩)
  change f s = 1/3 at hse
  change f t = 1/3 at hte
  have hsc : s < c := hs.2.lt_of_ne (by intro he; rw [he] at hse; linarith)
  have hct : c < t := ht.1.lt_of_ne (by intro he; rw [← he] at hte; linarith)
  refine ⟨s,t,hs.1,hsc,hct,ht.2,hse,hte,?_,?_⟩
  · intro r hr
    by_contra! h
    obtain ⟨u,hru,he⟩ := left r hr.1 h.le
    have hsu : s ≤ u := hl ⟨⟨hru.1,hru.2.trans (hr.2.trans hsc.le)⟩,he⟩
    have hr' := le_antisymm hr.2 (hsu.trans hru.2)
    rw [hr'] at h
    linarith
  · intro r hr
    by_contra! h
    obtain ⟨u,hru,he⟩ := right r hr.2 h.le
    have hut : u ≤ t := hu ⟨⟨hct.le.trans (hr.1.trans hru.1),hru.2⟩,he⟩
    have hr' := le_antisymm (hru.1.trans hut) hr.1
    rw [hr'] at h
    linarith

theorem make_passage (g : Minimizer n B) (hb : 1 ≤ B) {c : ℝ} (hc : c ∈ seg)
    (hc' : ‖g.x c‖ < 1/6) : Nonempty (Passage g.toRay) := by
  obtain ⟨s,t,hl,he,hf,hr,hs,ht,h1,h2⟩ := crossing_times g.pos_diff.continuous.norm
    (by rw [g.first]; linarith) (by rw [g.last]; linarith) hc hc'
  exact ⟨⟨s,t,c,hl,he,hf,hr,hs,ht,hc',h1,h2⟩⟩

#print axioms crossing_times
#print axioms make_passage
end Helmholtz.Concentration.P1S5Geometry
end

/-! Paper 3221–3224. Normalize the geodesic so that its two inner
crossings occur at 0 and 1. The outer time interval then fits a
single window depending only on the observation radius. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

variable {n : Medium} {g : Ray n} {B e : ℝ}

def Passage.middle (p : Passage g) : Ray n := g.reparam p.s p.t
def Passage.parameter (p : Passage g) (r : ℝ) := (r-p.s)/(p.t-p.s)
def window (B : ℝ) := 32*B+1

theorem Passage.gap (p : Passage g) : 0 < p.t-p.s :=
  sub_pos.mpr (p.enter.trans p.exit)

theorem Passage.position (p : Passage g) (r : ℝ) :
    p.middle.x (p.parameter r) = g.x r := by
  change g.x (p.s+(p.t-p.s)*((r-p.s)/(p.t-p.s))) = g.x r
  rw [mul_div_cancel₀ _ p.gap.ne']
  congr 1
  ring

theorem Passage.before_time (p : Passage g) : p.parameter 0 ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p.left) p.gap.le

theorem Passage.after_time (p : Passage g) : 1 ≤ p.parameter 1 := by
  rw [parameter,le_div_iff₀ p.gap]
  linarith [p.right]

theorem Passage.middle_time (p : Passage g) : p.parameter p.c ∈ Ioo 0 1 := by
  refine ⟨div_pos (sub_pos.mpr p.enter) p.gap,?_⟩
  rw [parameter,div_lt_iff₀ p.gap]
  linarith [p.exit]

theorem Passage.middle_first (p : Passage g) : ‖p.middle.x 0‖ = 1/3 := by
  rw [middle,Ray.reparam_first,p.first]

theorem Passage.middle_last (p : Passage g) : ‖p.middle.x 1‖ = 1/3 := by
  rw [middle,Ray.reparam_last,p.last]

theorem Passage.middle_hits (p : Passage g) : ‖p.middle.x (p.parameter p.c)‖ < 1/6 := by
  rw [p.position]
  exact p.hits

theorem passage_width (g : Minimizer n B) (hn : closeTwo n e) (he : e ≤ 1/2)
    (p : Passage g.toRay) : 1/3 ≤ 8*B*(p.t-p.s) := by
  have a := move_bound g.hx (g.speed_cap hn he) p.c p.s
  have b := move_bound g.hx (g.speed_cap hn he) p.t p.c
  rw [abs_of_pos (sub_pos.mpr p.enter)] at a
  rw [abs_of_pos (sub_pos.mpr p.exit)] at b
  have hl := norm_sub_norm_le (g.x p.s) (g.x p.c)
  rw [norm_sub_rev (g.x p.s)] at hl
  have hu := norm_sub_norm_le (g.x p.t) (g.x p.c)
  linarith [p.first,p.last,p.hits]

theorem time_bounded (g : Minimizer n B) (hn : closeTwo n e) (he : e ≤ 1/2)
    (p : Passage g.toRay) {r : ℝ} (hr : r ∈ seg) : |p.parameter r| ≤ window B := by
  rw [Passage.parameter,abs_div,abs_of_pos p.gap,div_le_iff₀ p.gap]
  have hw := passage_width g hn he p
  obtain ⟨h0,h1⟩ := hr
  unfold window
  rw [abs_le]
  constructor <;> linarith [p.left,p.right,p.gap]

#print axioms Passage.gap
#print axioms Passage.position
#print axioms Passage.before_time
#print axioms Passage.after_time
#print axioms Passage.middle_time
#print axioms Passage.middle_first
#print axioms Passage.middle_last
#print axioms Passage.middle_hits
#print axioms passage_width
#print axioms time_bounded
end Helmholtz.Concentration.P1S5Geometry
end
