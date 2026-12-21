import WFA2Fredholm
import WFA2Volume

/-!
Lemma 2.2. Construct the cut resolvent from uniqueness of the homogeneous
source equation. A right inverse from Fredholm is automatically a left
inverse. In particular the two volume equations needed for continuity
do not require separate solvability assumptions.
-/
noncomputable section
open Helmholtz.Direct.Cut
namespace Helmholtz.WFA2

theorem build_volume {B G : Resolvent} (hc : IsCompactOperator G)
    (hu : ∀ x, B (G x) = x → x = 0) :
    ∃ R : Resolvent, R = G + G * B * R ∧ R = G + R * B * G ∧
      IsCompactOperator R := by
  obtain ⟨J,hJ⟩ := source_inverse hc hu
  have h : (1 - B * G) * J = 1 := by
    apply ContinuousLinearMap.ext
    exact hJ
  have hinj : Function.Injective (1 - B * G : Resolvent) := by
    intro x y he
    apply sub_eq_zero.mp
    apply hu
    have hz := map_sub (1 - B * G : Resolvent) x y
    rw [he, sub_self] at hz
    exact (sub_eq_zero.mp (show x - y - B (G (x - y)) = 0 from hz)).symm
  have h' : J * (1 - B * G) = 1 := by
    have e : (1 - B * G) * (J * (1 - B * G)) = (1 - B * G) * 1 := by
      rw [← mul_assoc, h, one_mul, mul_one]
    apply ContinuousLinearMap.ext
    intro x
    exact hinj (DFunLike.congr_fun e x)
  refine ⟨G * J, ?_, ?_, hc.comp_clm J⟩
  · rw [sub_mul, one_mul] at h
    calc
      _ = G * (J - B * G * J) + G * B * (G * J) := by noncomm_ring
      _ = _ := by rw [h, mul_one]
  · rw [mul_sub, mul_one] at h'
    calc
      _ = G * (J - J * (B * G)) + G * J * B * G := by noncomm_ring
      _ = _ := by rw [h', mul_one]

#print axioms build_volume
end Helmholtz.WFA2
end
