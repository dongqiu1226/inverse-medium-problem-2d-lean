import InxSpectrum
import Helmholtz.P1S6Cone
import Helmholtz.P1HalfTurn

/-! Section 6.2. Compare the spectral and strip phases on the original
physical scale. A nonzero exact strip solution and arbitrary finite modal
superpositions test both signs. No completeness of the guided modes on an
open strip, or global scattering conclusion, is asserted. -/
noncomputable section
open scoped Real
namespace Helmholtz.Instability.P1Strip.WFC1
open Helmholtz.Optimality.AngularParity

theorem strip_phase (k l : ℝ) :
    phase (angular (k/l)) = Sphere.halfPhase l k := by
  rw [phase,angular,order,div_one,sub_add_cancel,Sphere.halfPhase,
    Sphere.factor,Sphere.parameter,Helmholtz.Optimality.AngularParity.turn,Complex.ofReal_mul]
  rw [mul_comm ((Real.sqrt ((k/l)^2+1/4):ℂ)) (π:ℂ)]

theorem spectral_phase_eq (k l : ℝ) :
    P1Sphere.factor (Sphere.parameter l k) = Sphere.halfPhase l k := by
  unfold P1Sphere.factor P1Sphere.clock Sphere.halfPhase Sphere.factor Helmholtz.Optimality.AngularParity.turn
  rw [Complex.ofReal_mul]
  congr 2
  ring

theorem exact_forward (k l : ℝ) (hl : l ≠ 0) (m : ℕ) (x y : ℝ) :
    guided k l m (x+π/l) (-y) = Sphere.halfPhase l k * guided k l m x y := by
  rw [guided_half k l hl,← strip_phase,phase,angular,order,div_one,sub_add_cancel]

theorem exact_pair (k l : ℝ) (hl : l ≠ 0) (m n : ℕ) (x y : ℝ) :
    guided k l m (x+π/l) (-y) * guided k l n (-(x+π/l)) (-y) =
    guided k l m x y * guided k l n (-x) y := by
  have back := exact_forward k l hl n (-(x+π/l)) (-y)
  rw [show -(x+π/l)+π/l = -x by ring,neg_neg] at back
  rw [exact_forward k l hl m,back]
  ring

def packet (k l : ℝ) (s : Finset ℕ) (a : ℕ → ℂ) (x y : ℝ) :=
  ∑ m ∈ s, a m * guided k l m x y

theorem packet_pair (k l : ℝ) (hl : l ≠ 0) (s t : Finset ℕ) (a b : ℕ → ℂ) (x y : ℝ) :
    packet k l s a (x+π/l) (-y) * packet k l t b (-(x+π/l)) (-y) =
    packet k l s a x y * packet k l t b (-x) y := by
  unfold packet
  simp only [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
  rw [mul_mul_mul_comm (a n) _ (b m),exact_pair k l hl n m]
  ring

theorem nonzero_guided (k l : ℝ) (hl : l ≠ 0) {m : ℕ} (hm : (m:ℝ) < order k l) :
    ∃ y, guided k l m 0 y ≠ 0 ∧
      second (fun z => guided k l m z y) 0 + second (guided k l m 0) y +
      (k:ℂ)^2 * index (l*y) * guided k l m 0 y = 0 := by
  obtain ⟨z,hz⟩ := ladder_nonzero _ (sub_pos.mpr hm) m
  refine ⟨z/l,?_,guided_pde k l hl m _ _⟩
  rw [guided,beam,mode,mul_div_cancel₀ _ hl]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hz)

#print axioms strip_phase
#print axioms spectral_phase_eq
#print axioms exact_forward
#print axioms exact_pair
#print axioms packet_pair
#print axioms nonzero_guided
end Helmholtz.Instability.P1Strip.WFC1
