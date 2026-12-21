import GeWKBError

/-!
Lemma 5.2, lines 1507–1513. Classification C.
Recover the Cartesian eikonal equation and the transport vector from
the polar arclength relation, including the correct power of n.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo

variable {X : ChartMap} {j : Polar} {s θ : ℝ} {φ : ScalarField}

theorem frame_squares (v u : Plane) :
    (inner ℝ v u)^2 + (inner ℝ v (quarter u))^2 = ‖v‖^2*‖u‖^2 := by
  have hh : quarter u = !₂[-u 1,u 0] := rfl
  rw [hh,coord_norm,coord_norm]
  simp [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
  <;> ring

theorem frame_gradient {u v : Plane} {n : ℝ} (hs : n*‖u‖^2 = 1)
    (hr : inner ℝ v u = 1) (ht : inner ℝ v (quarter u) = 0) :
    v = n • u ∧ ‖v‖^2 = n := by
  have hu : ‖u‖^2 ≠ 0 := by
    intro he
    rw [he,mul_zero] at hs
    exact zero_ne_one hs
  have hn : ‖v‖^2 = n := by
    apply mul_right_cancel₀ hu
    rw [hs,← frame_squares,hr,ht]
    norm_num
  have hcross : inner ℝ u v = inner ℝ v u := by rw [real_inner_comm]
  have he : ‖v - n • u‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hcross,hr,real_inner_self_eq_norm_sq,hn,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linear_combination n * hs
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he)),hn⟩

theorem phase_gradient {n : ℝ} (h : PolarAt X j s θ) (hj : 0 < j s θ)
    (hs : n*‖radial X s θ‖^2 = 1) (hφ : SmoothField φ (X s θ))
    (hp : Coincide (polarValue X φ) flat s θ) :
    grad φ (X s θ) = n • radial X s θ ∧ ‖grad φ (X s θ)‖^2 = n := by
  have hr := hp.radial_eq
  have ht := hp.angular_eq
  rw [radial_eval h hφ,← grad_eval,
    show radial flat s θ = 1 from (hasDerivAt_id' s).deriv] at hr
  rw [angular_eval h hφ,← grad_eval,h.at_point,real_inner_smul_right,
    show angular flat s θ = 0 from (hasDerivAt_const θ s).deriv] at ht
  exact frame_gradient hs hr ((mul_eq_zero.mp ht).resolve_left hj.ne')

#print axioms frame_squares
#print axioms frame_gradient
#print axioms phase_gradient
end Helmholtz.Paper.WKB
end
