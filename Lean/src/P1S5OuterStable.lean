import P1S5OuterCross

/-!
Class C. Lemma 5.9, source/main.tex 3221–3231.
Isolated physical ray estimates adapted from OuWindow, OuWindowStability, OuRadialTime, OuExtension.
The independent argument avoids the wave and field dependencies.
-/
/-! Paper 3223–3224. Control a pair of real affinely parametrized rays on a
fixed interval by the discrepancies at times zero and one. The velocity
bound is derived rather than assumed for the difference. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

variable {n : Medium} {R P K : ℝ}

def diffX (g h : Ray n) (s : ℝ) := g.x s-h.x s
def diffV (g h : Ray n) (s : ℝ) := g.v s-h.v s
def diffA (g h : Ray n) (s : ℝ) := g.a s-h.a s
def raySize (g h : Ray n) (s : ℝ) := ‖diffX g h s‖ + ‖diffV g h s‖
def endError (g h : Ray n) := ‖diffX g h 0‖ + ‖diffX g h 1‖
def symTime (R : ℝ) := Icc (-R) R

theorem diff_position (g h : Ray n) (s : ℝ) : HasDerivAt (diffX g h) (diffV g h s) s :=
  (g.hx s).sub (h.hx s)

theorem diff_velocity (g h : Ray n) (s : ℝ) : HasDerivAt (diffV g h) (diffA g h s) s :=
  (g.hv s).sub (h.hv s)

theorem size_continuous (g h : Ray n) : Continuous (raySize g h) :=
  (g.pos_diff.continuous.sub h.pos_diff.continuous).norm.add
    (g.vel_diff.continuous.sub h.vel_diff.continuous).norm

theorem sym_mem {t : ℝ} : t ∈ symTime R ↔ |t| ≤ R := abs_le.symm

theorem sym_zero (hr : 1 ≤ R) : 0 ∈ symTime R :=
  sym_mem.mpr (by rw [abs_zero]; linarith)

theorem sym_one (hr : 1 ≤ R) : 1 ∈ symTime R := sym_mem.mpr (by rwa [abs_one])

theorem sym_span {s t : ℝ} (hs : s ∈ symTime R) (ht : t ∈ symTime R) : |s-t| ≤ 2*R := by
  obtain ⟨hs₁,hs₂⟩ := hs
  obtain ⟨ht₁,ht₂⟩ := ht
  rw [abs_le]
  constructor <;> linarith

theorem velocity_recovery (g h : Ray n) (hr : 1 ≤ R) (hk : 0 ≤ K)
    (hb : ∀ t ∈ symTime R, ‖diffA g h t‖ ≤ K) {s : ℝ} (hs : s ∈ symTime R) :
    ‖diffV g h s‖ ≤ endError g h + 2*R*K := by
  have hd (t : ℝ) (ht : t ∈ symTime R) :
      ‖diffV g h t - diffV g h s‖ ≤ 2*R*K := by
    refine (move_bound_on (diff_velocity g h) (convex_Icc _ _) hb ht hs).trans ?_
    rw [mul_comm (2*R)]
    exact mul_le_mul_of_nonneg_left (sym_span ht hs) hk
  have he := affine_bound (diff_position g h) (convex_Icc _ _) hd (sym_one hr) (sym_zero hr)
  rw [sub_zero,one_smul,abs_one,mul_one,norm_sub_rev] at he
  have hu := norm_sub_norm_le (diffV g h s) (diffX g h 1 - diffX g h 0)
  unfold endError
  linarith [norm_sub_le (diffX g h 1) (diffX g h 0)]

theorem position_recovery (g h : Ray n) (hr : 1 ≤ R) (hk : 0 ≤ K)
    (hb : ∀ t ∈ symTime R, ‖diffV g h t‖ ≤ K) {s : ℝ} (hs : s ∈ symTime R) :
    ‖diffX g h s‖ ≤ endError g h + R*K := by
  have he := move_bound_on (diff_position g h) (convex_Icc _ _) hb hs (sym_zero hr)
  rw [sub_zero] at he
  have hu := he.trans (mul_le_mul_of_nonneg_left (sym_mem.mp hs) hk)
  unfold endError
  linarith [norm_sub_norm_le (diffX g h s) (diffX g h 0),norm_nonneg (diffX g h 1)]

#print axioms diff_position
#print axioms diff_velocity
#print axioms size_continuous
#print axioms sym_mem
#print axioms sym_zero
#print axioms sym_one
#print axioms sym_span
#print axioms velocity_recovery
#print axioms position_recovery
end Helmholtz.Concentration.P1S5Geometry
end

/-! Paper 3223. Absorb the C²-small perturbation once, uniformly even if
the two pairs of inner endpoints are arbitrarily close. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

variable {n : Medium} {R V e : ℝ}

def stableConst (R : ℝ) := 2*(R+2)

theorem stableConst_pos (hR : 1 ≤ R) : 0 < stableConst R := by
  unfold stableConst
  linarith

theorem window_stability (g h : Ray n) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hR : 1 ≤ R) (hV : 1 ≤ V) (hg : ∀ t, ‖g.v t‖ ≤ V) (hh : ∀ t, ‖h.v t‖ ≤ V)
    (hε : 8*R^2*(12*e*V^2) ≤ 1) :
    ∀ s ∈ symTime R, ‖g.x s - h.x s‖ ≤ stableConst R * endError g h := by
  have hs : (symTime R).Nonempty := ⟨0,sym_zero hR⟩
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn hs (size_continuous g h).continuousOn
  let P := raySize g h u
  let D := 12*e*V^2
  let E := endError g h
  have hp : 0 ≤ P := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have he0 := hn.sign
  have hd : 0 ≤ D := by unfold D; positivity
  have he' : 0 ≤ E := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hx (s : ℝ) (hs : s ∈ symTime R) : ‖g.x s-h.x s‖ ≤ P :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hm hs)
  have hv (s : ℝ) (hs : s ∈ symTime R) : ‖g.v s-h.v s‖ ≤ P :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hm hs)
  have ha (s : ℝ) (hs : s ∈ symTime R) : ‖diffA g h s‖ ≤ D*P :=
    acceleration_diff hn he hV (hg s) (hh s) (hx s hs) (hv s hs) (g.law s) (h.law s)
  have hb (s : ℝ) (hs : s ∈ symTime R) : ‖diffV g h s‖ ≤ E+2*R*(D*P) :=
    velocity_recovery g h hR (mul_nonneg hd hp) ha hs
  have hs' : 0 ≤ R := by linarith
  have hp₀ : P ≤ (E+R*(E+2*R*(D*P))) + (E+2*R*(D*P)) :=
    add_le_add (position_recovery g h hR (by positivity) hb hu) (hb u hu)
  have hδ : 2*R*(R+1)*D ≤ 1/2 := by
    change 8*R^2*D ≤ 1 at hε
    nlinarith [mul_le_mul_of_nonneg_right (show R ≤ R^2 by nlinarith) hd]
  intro s hs
  apply (hx s hs).trans
  change P ≤ stableConst R * E
  unfold stableConst
  nlinarith [mul_le_mul_of_nonneg_right hδ hp]

#print axioms stableConst_pos
#print axioms window_stability
end Helmholtz.Concentration.P1S5Geometry
end

/-! Paper 3223. Convert radial separation into time separation by comparing
the convex radial graph with its secant from the inner circle. This argument
gives a quantitative inverse estimate without differentiating a hitting time. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

variable {n : Medium} {e B R s t δ : ℝ}

theorem secant_bound (g : Ray n) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hf : flatHalf n) (hg : ‖g.x 0‖ = 1/3) (hs : ‖g.x s‖ = B)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ‖g.x (r*s)‖^2 ≤ (1-r)*(1/9) + r*B^2 := by
  have h := (g.radius_convex hn he hf).2 (mem_univ 0) (mem_univ s)
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  simp only [smul_eq_mul,mul_zero,zero_add,Ray.rad,hg,hs] at h
  linarith

theorem crossing_delay (g : Ray n) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hf : flatHalf n) (hB : 1 ≤ B) (hg : ‖g.x 0‖ = 1/3)
    (hs : ‖g.x s‖ = B) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hδ : 0 ≤ δ) (ht : B-‖g.x (r*s)‖ ≤ δ) :
    1-r ≤ 3*δ := by
  have hx := secant_bound g hn he hf hg hs hr
  have h1 := sub_nonneg.mpr hr.2
  have h2 : 1/9 ≤ B^2 := by nlinarith
  have h3 : ‖g.x (r*s)‖ ≤ B := by
    nlinarith [mul_le_mul_of_nonneg_left h2 h1,norm_nonneg (g.x (r*s))]
  have ha := mul_le_mul ht (show B+‖g.x (r*s)‖ ≤ 2*B by linarith)
    (by have := norm_nonneg (g.x (r*s)); linarith) hδ
  have hb : 2*B ≤ 3*(B^2-1/9) := by nlinarith
  have hp : 0 < 2*B := by linarith
  apply le_of_mul_le_mul_left _ hp
  nlinarith [mul_le_mul_of_nonneg_right hb h1]

theorem ray_time_gap (g h : Ray n) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hf : flatHalf n) (hB : 1 ≤ B) (hg : ‖g.x 0‖ = 1/3)
    (hs : ‖g.x s‖ = B) (ht : ‖h.x t‖ = B) (hw : |s| ≤ R)
    (hst : s*t ≥ 0) (hle : |t| ≤ |s|) (hδ : 0 ≤ δ)
    (hp : ‖g.x t-h.x t‖ ≤ δ) : |s-t| ≤ 3*δ*R := by
  have hnz : s ≠ 0 := by intro h; rw [h,hg] at hs; linarith
  let r := t/s
  have hr : r ∈ Icc (0:ℝ) 1 := by
    rcases lt_or_gt_of_ne hnz with h | h
    · have ht' : t ≤ 0 := by nlinarith
      rw [abs_of_nonpos ht',abs_of_neg h] at hle
      exact ⟨div_nonneg_of_nonpos ht' h.le,(div_le_iff_of_neg h).mpr (by linarith)⟩
    · have ht' : 0 ≤ t := by nlinarith
      rw [abs_of_nonneg ht',abs_of_pos h] at hle
      exact ⟨div_nonneg ht' h.le,(div_le_iff₀ h).mpr (by linarith)⟩
  have hr' : r*s = t := div_mul_cancel₀ _ hnz
  have hd : B - ‖g.x (r*s)‖ ≤ δ := by
    rw [hr',← ht]
    exact (norm_sub_norm_le _ _).trans (by rwa [norm_sub_rev])
  have hl := crossing_delay g hn he hf hB hg hs hr hδ hd
  rw [show s-t = (1-r)*s by linear_combination hr',abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hr.2)]
  exact mul_le_mul hl hw (abs_nonneg _) (by positivity)

#print axioms secant_bound
#print axioms crossing_delay
#print axioms ray_time_gap
end Helmholtz.Concentration.P1S5Geometry
end

/-! Lemma 5.9, lines 3223–3225. A single Lipschitz modulus controls
both outer endpoints. This also proves single-valuedness of the extension
on the inner pairs that occur on minimizing rays. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

variable {n : Medium} {e B R V s t : ℝ}

def extensionCost (R V : ℝ) := (1+3*V*R)*stableConst R

theorem radial_comparison (g h : Ray n) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hf : flatHalf n) (hB : 1 ≤ B) (hR : 1 ≤ R) (hV : 1 ≤ V)
    (hg : ∀ u, ‖g.v u‖ ≤ V) (hh : ∀ u, ‖h.v u‖ ≤ V)
    (hε : 8*R^2*(12*e*V^2) ≤ 1)
    (h₁ : ‖g.x 0‖ = 1/3) (h₂ : ‖h.x 0‖ = 1/3)
    (hs : ‖g.x s‖ = B) (ht : ‖h.x t‖ = B)
    (hw : |s| ≤ R) (hw' : |t| ≤ R) (hst : 0 ≤ s*t) :
    ‖g.x s-h.x t‖ ≤ extensionCost R V * endError g h := by
  let δ := stableConst R * endError g h
  have hδ : 0 ≤ δ := mul_nonneg (stableConst_pos hR).le
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have h₀ := window_stability g h hn he hR hV hg hh hε
  have hts : |s-t| ≤ 3*δ*R := by
    rcases le_total |t| |s| with hu | hu
    · exact ray_time_gap g h hn he hf hB h₁ hs ht hw hst hu hδ (h₀ _ (sym_mem.mpr hw'))
    rw [abs_sub_comm]
    exact ray_time_gap h g hn he hf hB h₂ ht hs hw' (by rwa [mul_comm]) hu hδ
      (by rw [norm_sub_rev]; exact h₀ _ (sym_mem.mpr hw))
  have hv := (move_bound g.hx hg s t).trans
    (mul_le_mul_of_nonneg_left hts (by linarith))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g.x t) _).trans ?_
  refine (add_le_add hv (h₀ _ (sym_mem.mpr hw'))).trans_eq ?_
  unfold δ extensionCost
  ring

theorem stable_passages (g h : Minimizer n B) (hn : closeTwo n e) (he : e ≤ 1/2)
    (hf : flatHalf n) (hB : 1 ≤ B)
    (hε : 8*(window B)^2*(12*e*(8*B)^2) ≤ 1)
    (p : Passage g.toRay) (q : Passage h.toRay) :
    ‖g.x 0-h.x 0‖ ≤ extensionCost (window B) (8*B)*endError p.middle q.middle ∧
    ‖g.x 1-h.x 1‖ ≤ extensionCost (window B) (8*B)*endError p.middle q.middle := by
  have hp := g.speed_reparam hn he p.left (sub_nonneg.mp p.gap.le) p.right
  have hq := h.speed_reparam hn he q.left (sub_nonneg.mp q.gap.le) q.right
  have hs {s t : ℝ} := radial_comparison (s:=s) (t:=t) p.middle q.middle hn he hf hB
    (show 1 ≤ window B by unfold window; linarith) (show 1 ≤ 8*B by linarith)
    hp hq hε p.middle_first q.middle_first
  constructor
  · rw [← p.position 0,← q.position 0]
    exact hs (by rw [p.position,g.first]) (by rw [q.position,h.first])
      (time_bounded g hn he p (left_mem_Icc.mpr zero_le_one))
      (time_bounded h hn he q (left_mem_Icc.mpr zero_le_one))
      (mul_nonneg_of_nonpos_of_nonpos p.before_time q.before_time)
  · rw [← p.position 1,← q.position 1]
    exact hs (by rw [p.position,g.last]) (by rw [q.position,h.last])
      (time_bounded g hn he p (right_mem_Icc.mpr zero_le_one))
      (time_bounded h hn he q (right_mem_Icc.mpr zero_le_one))
      (mul_nonneg (zero_le_one.trans p.after_time) (zero_le_one.trans q.after_time))

#print axioms radial_comparison
#print axioms stable_passages
end Helmholtz.Concentration.P1S5Geometry
end
