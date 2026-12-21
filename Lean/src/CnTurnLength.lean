import CnDirectionChange

/-!
Appendix A, lines 2752–2755. Geodesic convexity bounds the negative Euclidean turning. Positive turning is recovered from winding, with only coarse first derivatives in the constants.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


variable {m : Fn} {I : Set ℝ} {Y : Family} {P : ℝ → ℝ} {ρ C D t : ℝ}

theorem metric_speed (hm : Bounds m C) (g : ShorteningLaw m I Y P) (ht : t ∈ I)
    (u : ℝ) :
    width P t / C ≤ ‖tangent Y t u‖ ∧ ‖tangent Y t u‖ ≤ C * width P t := by
  have hw : 0 < width P t := mul_pos (by norm_num) (g.positive t ht)
  have hC := hm.cp
  have hp := hm.pos (Y t u)
  have hu : m (Y t u)*‖tangent Y t u‖^2 = (width P t)^2 := g.unit t ht u
  have h₂ : C ≤ C^2 := by nlinarith [hm.one]
  constructor
  · rw [div_le_iff₀ hC]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← hu,mul_comm]
    exact mul_le_mul_of_nonneg_left ((hm.upper _).trans h₂) (sq_nonneg _)
  · apply le_of_sq_le_sq _ (by positivity)
    have he : ‖tangent Y t u‖^2 = 1/m (Y t u)*(width P t)^2 := by
      rw [← hu]; field_simp
    rw [he,mul_pow]
    exact mul_le_mul_of_nonneg_right ((hm.inv _).trans h₂) (sq_nonneg _)

theorem wedge_cap (v w : Plane) : |wedge v w| ≤ ‖v‖*‖w‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,wedge_square,mul_pow]
  exact sub_le_self _ (sq_nonneg _)

theorem dir_regular (hs : ContDiff ℝ ∞ m) (hc : Coefficient m D)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : t ∈ I) :
    ContDiff ℝ ∞ (Evolution.direction m P Y t) :=
  contDiff_iff_contDiffAt.mpr fun u ↦ space_chart (direction_smooth hs hc h g ht u)

theorem turn_cap (hs : ContDiff ℝ ∞ m) (hc : Coefficient m D) (hm : Bounds m C)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : t ∈ I)
    (hP : P t ≤ π*ρ) (hk : ∀ u, 0 < curvature m P Y t u) (u : ℝ) :
    ‖deriv (Evolution.direction m P Y t) u‖ ≤ signedTurn (Evolution.direction m P Y) t u +
      C*(2*(π*ρ))*C^2 := by
  have hw : 0 < width P t := mul_pos (by norm_num) (g.positive t ht)
  have hC := hm.cp
  have h₁ := mul_le_mul_of_nonneg_left (show width P t ≤ 2*(π*ρ) by
    unfold width; linarith) hC.le
  have h₂ := (wedge_cap (tangent Y t u) (force m (Y t u))).trans
    (mul_le_mul ((metric_speed hm g ht u).2.trans h₁) (hm.force_bound _)
      (norm_nonneg _) ((norm_nonneg _).trans ((metric_speed hm g ht u).2.trans h₁)))
  have h₃ := (neg_le_abs _).trans h₂
  have hd := (dir_regular hs hc h g ht).differentiable (by simp) u
  rw [turn_abs hd (unit_dir hc g ht)]
  change |signedTurn (Evolution.direction m P Y) t u| ≤ _
  rw [signed_eq hs hc h g ht]
  have h₄ := mul_pos hw (hk u)
  exact abs_le.mpr ⟨by linarith,by linarith [abs_nonneg (wedge (tangent Y t u) (force m (Y t u)))]⟩

def variationCap (C ρ : ℝ) := 2*π+C*(2*(π*ρ))*C^2

theorem signed_cont {d : Family} (hd : ContDiff ℝ ∞ (d t)) : Continuous (signedTurn d t) := by
  have hi := hd.continuous_deriv (by simp)
  have hj {z : ℝ → Plane} (hz : Continuous z) (i : Fin 2) :
      Continuous (fun s ↦ z s i) := by
    simpa only [Function.comp_def,proj_eval] using (proj i).continuous.comp hz
  exact ((hj hd.continuous 0).mul (hj hi 1)).sub ((hj hd.continuous 1).mul (hj hi 0))

theorem turn_bound (hs : ContDiff ℝ ∞ m) (hc : Coefficient m D) (hm : Bounds m C)
    (hf : flatOutside m ρ) (hρ : 0 < ρ) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (ht : 0 ≤ t) (hi : Icc 0 t ⊆ I)
    (hY : Y 0 = circle ρ) (hP : P 0 = π*ρ) (hp : P t ≤ π*ρ)
    (hk : ∀ u, 0 < curvature m P Y t u) :
    (∫ u in (0:ℝ)..1, ‖deriv (Evolution.direction m P Y t) u‖) ≤ variationCap C ρ := by
  have hx := hi (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  have hd := dir_regular hs hc h g hx
  have hu := (hd.continuous_deriv (by simp)).norm.intervalIntegrable (μ := volume) 0 1
  have hv := (signed_cont (d := Evolution.direction m P Y) (t := t) hd).intervalIntegrable
    (μ := volume) 0 1
  have he := turn_integral hs hc hf hρ h g ht hi hY hP
  unfold averageU at he
  have hβ : IntervalIntegrable (fun _ ↦ C*(2*(π*ρ))*C^2) volume (0:ℝ) 1 :=
    intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on zero_le_one hu (hv.add hβ)
    (fun u _ ↦ turn_cap hs hc hm h g hx hp hk u)).trans ?_
  rw [intervalIntegral.integral_add hv intervalIntegrable_const,he,
    intervalIntegral.integral_const]
  simp [variationCap]

#print axioms metric_speed
#print axioms wedge_cap
#print axioms dir_regular
#print axioms turn_cap
#print axioms signed_cont
#print axioms turn_bound

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
