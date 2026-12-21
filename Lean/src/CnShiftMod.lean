import CnFilled

/-!
Lemma 2.1. Control regularization by the modulus of the continuous optical force on a closed disk. No Lipschitz bound for the original force is used.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace


open Mollify

variable {m f : Fn} {x y a z u : Plane} {G d r B ε : ℝ}

def modulus (m : Fn) (B r ε : ℝ) :=
  ∀ x z : Plane, ‖x‖+r < B → ‖z‖ ≤ r → ‖force m x-force m (x-z)‖ ≤ ε

theorem choose_radius {R : ℝ} (hm : Continuous (force m)) (hR : R < B)
    (he : 0 < ε) : ∃ r : ℝ, 0 < r ∧ R+r < B ∧ modulus m B r ε := by
  have hc := (isCompact_closedBall (0:Plane) B).uniformContinuousOn_of_continuous
    hm.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc ε he
  let r := min (δ/2) ((B-R)/2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hR))
  have h₀ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h₁ : R+r < B := by linarith [show r ≤ (B-R)/2 from min_le_right _ _]
  refine ⟨r,hr,h₁,?_⟩
  intro x z hx hz
  have hu : x ∈ Metric.closedBall (0:Plane) B := by
    rw [Metric.mem_closedBall,dist_zero_right]; linarith
  have hv : x-z ∈ Metric.closedBall (0:Plane) B := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl hz).trans hx.le)
  have hw : dist x (x-z) < δ := by rw [dist_eq_norm,sub_sub_cancel]; exact hz.trans_lt h₀
  have hq := (hd _ hu _ hv hw).le
  rwa [dist_eq_norm] at hq

theorem accel_mod (x u y : Plane) (he : ‖force m x-force m u‖ ≤ ε) :
    ‖acceleration m x y - acceleration m u y‖ ≤
      3/2*ε*‖y‖^2 := by
  let w := force m x - force m u
  have heq : acceleration m x y - acceleration m u y =
      (‖y‖^2/2) • w - (inner ℝ y w) • y := by
    rw [acceleration,acceleration,show w = force m x - force m u by rfl,inner_sub_right,smul_sub,sub_smul]
    abel
  rw [heq]
  have h₀ : ‖w‖ ≤ ε := he
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    0 ≤ ‖y‖^2/2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (by positivity))
    (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h₀ (norm_nonneg y))) (norm_nonneg y))).trans_eq (by ring)

theorem move_lower (hm : modulus m B r ε) (hx : ‖x‖+r < B)
    (hr : 3*G*ε ≤ d) (hz : ‖z‖ ≤ r)
    (hp : Positive m f d (x-z)) (hg : ‖fderiv ℝ f (x-z)‖ ≤ G) (y a : Plane) :
    d/2*‖y‖^2 - G*‖a-acceleration m x y‖ ≤ second f (x-z) y a := by
  have hG := (norm_nonneg _).trans hg
  have hΔ := accel_mod x (x-z) y (hm _ _ hx hz)
  have hv := mul_le_mul_of_nonneg_left hΔ hG
  have hb := mul_le_mul_of_nonneg_right hr (sq_nonneg ‖y‖)
  have hs := second_move hg y (acceleration m x y) (acceleration m (x-z) y)
  rw [second_metric] at hs
  have ht := second_move hg y a (acceleration m x y)
  linarith only [hp.2 y,hv,hb,hs,ht]

theorem lower_cont (hm : Continuous (force m)) (d G : ℝ) (x y a : Plane) :
    Continuous (testLower m d G x y a) := by
  have hc : Continuous (fun t ↦ force m (arc x y a t)) := hm.comp (by unfold arc; fun_prop)
  unfold testLower acceleration speedAlong
  fun_prop

theorem window {B : ℝ} (hm : Continuous (force m)) (hd : 0 < d)
    (hx : ‖x‖+r < B) (hy : y ≠ 0) (G : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ s, |s| ≤ T →
      ‖arc x y (acceleration m x y) s‖+r < B ∧
      d/4*‖y‖^2 ≤ testLower m d G x y (acceleration m x y) s := by
  let a := acceleration m x y
  have hc : Continuous (fun s ↦ ‖arc x y a s‖+r) := by unfold arc; fun_prop
  have h₁ : ‖arc x y a 0‖+r < B := by simpa [arc] using hx
  have h₂ : d/4*‖y‖^2 < testLower m d G x y a 0 := by
    have hn := norm_pos_iff.mpr hy
    simp [testLower,speedAlong,arc,a]
    nlinarith [mul_pos hd (sq_pos_of_pos hn)]
  obtain ⟨u,hu,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hc.continuousAt (Iio_mem_nhds h₁))
      ((lower_cont hm d G x y a).continuousAt (Ioi_mem_nhds h₂)))
  refine ⟨u/2,by positivity,?_⟩
  intro s hs
  have hb : s ∈ Metric.ball (0:ℝ) u := by rw [Metric.mem_ball,Real.dist_eq,sub_zero]; linarith
  have hh : ‖arc x y a s‖+r < B ∧ d/4*‖y‖^2 < testLower m d G x y a s := hball hb
  exact ⟨hh.1,hh.2.le⟩


#print axioms choose_radius
#print axioms accel_mod
#print axioms move_lower
#print axioms lower_cont
#print axioms window

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
