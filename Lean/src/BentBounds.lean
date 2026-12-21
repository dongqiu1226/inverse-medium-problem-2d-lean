import BentLine

/-!
Lemma 2.1. Translating the center of an arc by z changes the
connection by O(‖z‖). A common support radius depends only on the
coefficient bound C, the positive margin d and the gradient bound G.
The small time neighborhood may depend on the individual test vector.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Mollify

variable {m f : Fn} {x y a z u : Plane} {C G d r : ℝ}

theorem accel_gap (hm : Coefficient m C) (x u y : Plane) :
    ‖acceleration m x y - acceleration m u y‖ ≤
      3/2*((C^2+C^4)*‖x-u‖)*‖y‖^2 := by
  let w := force m x - force m u
  have he : acceleration m x y - acceleration m u y =
      (‖y‖^2/2) • w - (inner ℝ y w) • y := by
    rw [acceleration,acceleration,show w = force m x - force m u by rfl,inner_sub_right,smul_sub,sub_smul]
    abel
  rw [he]
  have h₀ : ‖w‖ ≤ (C^2+C^4)*‖x-u‖ := hm.force_lip _ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    0 ≤ ‖y‖^2/2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (by positivity))
    (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h₀ (norm_nonneg y))) (norm_nonneg y))).trans_eq (by ring)

theorem second_move (hg : ‖fderiv ℝ f u‖ ≤ G) (y a b : Plane) :
    second f u y b - G*‖a-b‖ ≤ second f u y a := by
  have h : |fderiv ℝ f u (a-b)| ≤ G*‖a-b‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f u).le_opNorm _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  rw [map_sub] at h
  unfold second
  linarith [(abs_le.mp h).1]

theorem translated_second (hm : Coefficient m C)
    (hr : 3*G*((C^2+C^4)*r) ≤ d) (hz : ‖z‖ ≤ r)
    (hp : Positive m f d (x-z)) (hg : ‖fderiv ℝ f (x-z)‖ ≤ G) (y a : Plane) :
    d/2*‖y‖^2 - G*‖a-acceleration m x y‖ ≤ second f (x-z) y a := by
  have hG := (norm_nonneg _).trans hg
  have hΔ := accel_gap hm x (x-z) y
  rw [sub_sub_cancel] at hΔ
  have hv : G*‖acceleration m x y - acceleration m (x-z) y‖ ≤ d/2*‖y‖^2 := by
    have ht := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ C^2+C^4)
    calc
      _ ≤ G*(3/2*((C^2+C^4)*r)*‖y‖^2) :=
        mul_le_mul_of_nonneg_left (hΔ.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht (by norm_num)) (sq_nonneg _))) hG
      _ = (3*G*((C^2+C^4)*r))*(‖y‖^2/2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ ‖y‖^2/2)).trans_eq
        (by ring)
  have hs := second_move hg y (acceleration m x y) (acceleration m (x-z) y)
  rw [second_metric] at hs
  have ht := second_move hg y a (acceleration m x y)
  linarith [hp.2 y]

def testLower (m : Fn) (d G : ℝ) (x y a : Plane) (s : ℝ) :=
  d/2*‖speedAlong y a s‖^2 - G*‖a-acceleration m (arc x y a s) (speedAlong y a s)‖

theorem test_continuous (hm : Coefficient m C) (d G : ℝ) (x y a : Plane) :
    Continuous (testLower m d G x y a) := by
  have hpair : Continuous (fun p : Plane => (p,(0:Plane))) := by fun_prop
  have hf : Continuous (force m) := (hm.field_cont.comp hpair).snd
  have hc : Continuous (fun t => force m (arc x y a t)) := hf.comp (by unfold arc; fun_prop)
  unfold testLower acceleration speedAlong
  fun_prop

theorem time_interval {B : ℝ} (hm : Coefficient m C) (hd : 0 < d)
    (hx : ‖x‖+r < B) (hy : y ≠ 0) (G : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ s, |s| ≤ T →
      ‖arc x y (acceleration m x y) s‖+r < B ∧
      d/4*‖y‖^2 ≤ testLower m d G x y (acceleration m x y) s := by
  let a := acceleration m x y
  have hc : Continuous (fun s => ‖arc x y a s‖+r) := by unfold arc; fun_prop
  have h₁ : ‖arc x y a 0‖+r < B := by simpa [arc] using hx
  have h₂ : d/4*‖y‖^2 < testLower m d G x y a 0 := by
    have hn := norm_pos_iff.mpr hy
    simp [testLower,speedAlong,arc,a]
    nlinarith [mul_pos hd (sq_pos_of_pos hn)]
  obtain ⟨u,hu,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hc.continuousAt (Iio_mem_nhds h₁))
      ((test_continuous hm d G x y a).continuousAt (Ioi_mem_nhds h₂)))
  refine ⟨u/2,by positivity,?_⟩
  intro s hs
  have hb : s ∈ Metric.ball (0:ℝ) u := by rw [Metric.mem_ball,Real.dist_eq,sub_zero]; linarith
  have hh : ‖arc x y a s‖+r < B ∧ d/4*‖y‖^2 < testLower m d G x y a s := hball hb
  exact ⟨hh.1,hh.2.le⟩

#print axioms accel_gap
#print axioms second_move
#print axioms translated_second
#print axioms test_continuous
#print axioms time_interval

end Helmholtz.Concentration.Shortening.Rounding.Mollify
end
