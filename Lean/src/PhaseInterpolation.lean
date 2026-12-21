import PhaseTangent

/-!
Lemma 5.4. Explicit squared interpolation on the periodic endpoint square.
The observation step r is arbitrary and positive. Periodicity prevents
a seam term at either end of the translated first coordinate.
-/
noncomputable section
namespace Helmholtz.Simple.PhaseLift
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def energy (L : ℝ) (p : Phase) := boxMass L (fun x y => p x y^2)

theorem translated {g : ℝ → ℝ} {L : ℝ} (hc : Continuous g)
    (hp : Function.Periodic g L) (d : ℝ) :
    (∫ x in (0:ℝ)..L, g (x+d)) = ∫ x in (0:ℝ)..L, g x := by
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 d) (hc.intervalIntegrable (μ := volume) d (d+L))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 L) (hc.intervalIntegrable (μ := volume) L (d+L))
  have he : (∫ x in L..d+L, g x) = ∫ x in (0:ℝ)..d, g x := by
    calc
      _ = ∫ x in (0:ℝ)..d, g (L+x) := by
        rw [intervalIntegral.integral_comp_add_left,add_zero,add_comm L d]
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t _
        change g (L+t) = g t
        rw [add_comm]
        exact hp t
  have h₃ : (fun x => g (x+d)) = fun x => g (d+x) := funext fun x => by rw [add_comm]
  rw [h₃,intervalIntegral.integral_comp_add_left,add_zero]
  linarith only [he,h₁,h₂]

def shift (p : Phase) (d x y : ℝ) := (p (x+d) y)^2

theorem shift_joint {p : Phase} (hc : Joint p) (d : ℝ) :
    Joint (shift p d) := by
  have ht : Continuous (fun z : Pair => (z.1+d,z.2)) := by fun_prop
  exact (hc.comp ht).pow 2

theorem shift_energy {p : Phase} {L : ℝ} (hL : 0 ≤ L) (hc : Joint p)
    (hp : ∀ y, Function.Periodic (fun x => p x y) L) (d : ℝ) :
    boxMass L (shift p d) = energy L p := by
  let g := fun x => ∫ y in (0:ℝ)..L, p x y^2
  have hs : Joint (fun x y => p x y^2) := by
    have he : shift p 0 = (fun x y => p x y^2) := by
      funext x y
      simp only [shift,add_zero]
    rw [← he]
    exact shift_joint hc 0
  have hg : Continuous g := joint_outer hs hL
  have ht : Function.Periodic g L := by
    intro x
    apply intervalIntegral.integral_congr
    intro y _
    exact congrArg (fun a : ℝ => a^2) (hp y x)
  exact translated hg ht d

theorem box_scale (G : Phase) (c L : ℝ) :
    boxMass L (fun x y => c * G x y) = c * boxMass L G := by
  unfold boxMass
  simp_rw [intervalIntegral.integral_const_mul]

theorem box_const (c L : ℝ) : boxMass L (fun _ _ => c) = L^2*c := by
  simp [boxMass,pow_two,mul_assoc]

def neighbors (p : Phase) (r : ℝ) : Phase := fun x y =>
  shift p (-2*r) x y + shift p (-r) x y + shift p r x y + shift p (2*r) x y

theorem neighbors_joint {p : Phase} (hc : Joint p) (r : ℝ) : Joint (neighbors p r) :=
  sum_joint (sum_joint (sum_joint (shift_joint hc _) (shift_joint hc _)) (shift_joint hc _))
    (shift_joint hc _)

theorem neighbors_energy {p : Phase} {L : ℝ} (hL : 0 ≤ L) (hc : Joint p)
    (hp : ∀ y, Function.Periodic (fun x => p x y) L) (r : ℝ) :
    boxMass L (neighbors p r) = 4 * energy L p := by
  have h := shift_joint hc
  have h₁ := sum_joint (h (-2*r)) (h (-r))
  have h₂ := sum_joint h₁ (h r)
  unfold neighbors
  rw [box_add h₂ (h (2*r)) hL,box_add h₁ (h r) hL,box_add (h (-2*r)) (h (-r)) hL]
  simp_rw [shift_energy hL hc hp]
  ring

theorem interpolation {p : Phase} {L M : ℝ} (hL : 0 ≤ L)
    (hc : Regular p M) (hm : 0 ≤ M) (hp : ∀ y, Function.Periodic (fun x => p x y) L)
    {r : ℝ} (hr : 0 ≤ r) :
    (12*r)^2 * energy L (tangent p) ≤
      1040 * energy L p + 12800*L^2*M^2*r^10 := by
  let G := fun x y => (12*r)^2 * tangent p x y ^ 2
  let H := fun x y => 260 * neighbors p r x y
  let Z : Phase := fun _ _ => 2 * (80*M*r^5)^2
  have hG : Joint G := continuous_const.mul ((tangent_cont hc).pow 2)
  have hH : Joint H := continuous_const.mul (neighbors_joint hc.1.continuous r)
  have hZ : Joint Z := continuous_const
  have hb := box_mono hG (sum_joint hH hZ) hL (fun x _ y _ => tangent_point hc hm hr x y)
  rw [box_add hH hZ hL] at hb
  unfold G H Z at hb
  rw [box_scale (fun x y => tangent p x y^2),box_scale (neighbors p r),
    neighbors_energy hL hc.1.continuous hp,box_const] at hb
  change (12*r)^2 * boxMass L (fun x y => tangent p x y^2) ≤ _
  linarith only [hb]

theorem balanced {p : Phase} {L M : ℝ} (hL : 0 ≤ L)
    (hc : Regular p M) (hm : 0 ≤ M) (hp : ∀ y, Function.Periodic (fun x => p x y) L)
    {r : ℝ} (hr : 0 < r) (hs : energy L p ≤ L^2*M^2*r^10) :
    energy L (tangent p) ≤ 97 * L^2*M^2*r^8 := by
  have hb := interpolation hL hc hm hp hr.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 12*r by positivity))
  have h₀ : 0 ≤ L^2*M^2*r^10 := by positivity
  linarith only [hb,hs,h₀]

#print axioms translated
#print axioms shift_joint
#print axioms shift_energy
#print axioms box_scale
#print axioms box_const
#print axioms neighbors_joint
#print axioms neighbors_energy
#print axioms interpolation
#print axioms balanced
end Helmholtz.Simple.PhaseLift
end
