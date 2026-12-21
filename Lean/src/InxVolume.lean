import InxChannels

/-!
TeX 1457–1473. The difference identity is derived from the two
Lippmann–Schwinger equations and symmetry. Neither a bound on the
difference operator nor a solution matching the other medium is assumed.
The spatial pairing is bilinear, with the sign of the outgoing plane
wave encoded in the wave argument.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

variable {ν : Measure Plane} [IsFiniteMeasure ν]

def couple (x y : Field ν) : ℂ := inner ℂ (barField x) y

theorem couple_integral (x y : Field ν) :
    couple x y = ∫ z, x z * y z ∂ν := by
  rw [couple,MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [bar_point x] with z he
  simp [he,RCLike.inner_apply,mul_comm]

theorem couple_symm (x y : Field ν) : couple x y = couple y x := by
  rw [couple_integral,couple_integral]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem couple_sub (x y z : Field ν) :
    couple x (y-z) = couple x y - couple x z := inner_sub_right _ _ _

theorem couple_scale (x y : Field ν) (c : ℂ) :
    couple x (c • y) = c * couple x y := inner_smul_right _ _ _

def Reciprocal (T : EndField ν) : Prop := ∀ x y, couple x (T y) = couple y (T x)

theorem symmetric_multiplier {v : Field ν} {M : EndField ν} (h : Multiplies v M) :
    Reciprocal M := by
  intro x y
  rw [couple_integral,couple_integral]
  refine integral_congr_ae ?_
  filter_upwards [h y,h x] with z hy hx
  rw [hy,hx]
  ring

theorem diff_mult {a b : Field ν} {A B : EndField ν}
    (ha : Multiplies a A) (hb : Multiplies b B) : Multiplies (a-b) (A-B) := by
  intro u
  filter_upwards [ha u,hb u,Lp.coeFn_sub a b,Lp.coeFn_sub (A u) (B u)]
    with z h₁ h₂ h₃ h₄
  rw [ContinuousLinearMap.sub_apply,h₄,h₃,Pi.sub_apply,Pi.sub_apply,h₁,h₂,sub_mul]

/-- G is the restricted free outgoing volume operator.
A is multiplication by n−1. S is the correction to the incident state. -/
def VolumeEquation (k : ℝ) (G A S : EndField ν) : Prop :=
  ∀ x, S x = (k:ℂ)^2 • G (A (x+S x))

theorem cross_identity {k : ℝ} {G A B S T : EndField ν}
    (hg : Reciprocal G) (ha : Reciprocal A)
    (hs : VolumeEquation k G A S) (ht : VolumeEquation k G B T) (x y : Field ν) :
    couple y (A (x+S x)) - couple x (B (y+T y)) =
      couple (x+S x) ((A-B) (y+T y)) := by
  let X := x+S x
  let Y := y+T y
  have ex : x = X - (k:ℂ)^2 • G (A X) := by
    unfold X
    rw [← hs x,add_sub_cancel_right]
  have ey : y = Y - (k:ℂ)^2 • G (B Y) := by
    unfold Y
    rw [← ht y,add_sub_cancel_right]
  have e₁ : couple y (A X) =
      couple X (A Y) - (k:ℂ)^2 * couple (A X) (G (B Y)) := by
    calc
      _ = couple (A X) (Y - (k:ℂ)^2 • G (B Y)) := by rw [← ey,couple_symm]
      _ = _ := by rw [couple_sub,couple_scale,couple_symm (A X) Y,ha Y X]
  have e₂ : couple x (B Y) =
      couple X (B Y) - (k:ℂ)^2 * couple (B Y) (G (A X)) := by
    calc
      _ = couple (B Y) (X - (k:ℂ)^2 • G (A X)) := by rw [← ex,couple_symm]
      _ = _ := by rw [couple_sub,couple_scale,couple_symm (B Y) X]
  change couple y (A X) - couple x (B Y) = couple X ((A-B) Y)
  rw [e₁,e₂,hg (A X) (B Y),ContinuousLinearMap.sub_apply,couple_sub]
  ring

theorem reciprocal_response {k : ℝ} {G A S : EndField ν}
    (hg : Reciprocal G) (ha : Reciprocal A) (hs : VolumeEquation k G A S)
    (x y : Field ν) : couple x (A (y+S y)) = couple y (A (x+S x)) := by
  have h := cross_identity hg ha hs hs x y
  have hz : couple (x+S x) 0 = 0 := inner_zero_right _
  rw [sub_self,ContinuousLinearMap.zero_apply,hz,sub_eq_zero] at h
  exact h.symm

def volumeProbe (k : ℝ) (A S : EndField ν) (g f : Field ν) :=
  (k:ℂ)^2 * couple g (A (f+S f))

theorem probe_integral (k : ℝ) {a : Field ν} {A : EndField ν} (ha : Multiplies a A)
    (S : EndField ν) (g f : Field ν) :
    volumeProbe k A S g f = (k:ℂ)^2 * ∫ z, g z * a z * (f+S f) z ∂ν := by
  rw [volumeProbe,couple_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ha (f+S f)] with z hz
  rw [hz,mul_assoc]

theorem probe_difference {k : ℝ} {a b : Field ν} {G A B S T : EndField ν}
    (hg : Reciprocal G) (ha : Multiplies a A) (hb : Multiplies b B)
    (hs : VolumeEquation k G A S) (ht : VolumeEquation k G B T) (g f : Field ν) :
    volumeProbe k A S g f - volumeProbe k B T g f =
      pairResponse k (a-b) (A-B) S T (lift (a-b) (A-B) g) (lift (a-b) (A-B) f) := by
  rw [volumeProbe,volumeProbe,← mul_sub,reciprocal_response hg (symmetric_multiplier ha) hs,
    cross_identity hg (symmetric_multiplier ha) hs ht]
  change _ = (k:ℂ)^2 * inner ℂ
    (barField (left S (lift (a-b) (A-B) g))) (right (a-b) (A-B) T (lift (a-b) (A-B) f))
  rw [left_on_lift,right_on_lift (diff_mult ha hb)] <;> rfl

def farProbe (k : ℝ) (A S : EndField ν) (β α : ℝ) :=
  farPrefactor k * volumeProbe k A S (outgoing ν k β) (incoming ν k α)

def pointProbe (k : ℝ) (A S : EndField ν) (p : ℝ → Field ν)
    (common : ℝ → ℝ → ℂ) (β α : ℝ) := common β α + volumeProbe k A S (p β) (p α)

def pairData {X : Type*} (x y : X) (i : Bool) := if i then y else x

theorem probe_measurements {k : ℝ} {a b : Field ν} {G A B S T : EndField ν}
    (hg : Reciprocal G) (ha : Multiplies a A) (hb : Multiplies b B)
    (hs : VolumeEquation k G A S) (ht : VolumeEquation k G B T)
    (p : ℝ → Field ν) (common : ℝ → ℝ → ℂ) :
    let L := lift (a-b) (A-B)
    let Q := pairResponse k (a-b) (A-B) S T
    let F := pairData (farProbe k A S) (farProbe k B T)
    let P := pairData (pointProbe k A S p common) (pointProbe k B T p common)
    arcError F^2 =
      areaEnergy (measurement Q (L ∘ outgoing ν k) (L ∘ incoming ν k) (farPrefactor k)) ∧
    arcError P^2 = areaEnergy (measurement Q (L ∘ p) (L ∘ p) 1) := by
  dsimp only
  constructor
  · rw [arc_sq]
    congr 1
    funext β α
    simp only [pairData,Bool.false_eq_true,if_false,if_true,farProbe,← mul_sub,
      probe_difference hg ha hb hs ht,measurement,Function.comp_apply]
  · rw [arc_sq]
    congr 1
    funext β α
    simp only [pairData,Bool.false_eq_true,if_false,if_true,pointProbe,add_sub_add_left_eq_sub,
      probe_difference hg ha hb hs ht,measurement,one_mul,Function.comp_apply]

#print axioms couple_integral
#print axioms couple_symm
#print axioms couple_sub
#print axioms couple_scale
#print axioms symmetric_multiplier
#print axioms diff_mult
#print axioms cross_identity
#print axioms reciprocal_response
#print axioms probe_integral
#print axioms probe_difference
#print axioms probe_measurements

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
