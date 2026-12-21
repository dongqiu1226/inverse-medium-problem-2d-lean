import P1S5Actual

/-!
Class C. Lemma 5.9, source/main.tex 3027–3030, 3050–3058.
The π-shift changes the generator data by (-1)^(k+1) in degree k
and changes every evolved correction by a minus sign.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Cone Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real
open scoped ComplexConjugate
set_option maxHeartbeats 1350000

def turn (a : GeneratorData) : GeneratorData :=
  fun k l => (-1:ℂ)^(k+1)*a k l

theorem turn_bar (a : GeneratorData) : turn (barData a) = barData (turn a) := by
  funext k l
  simp [turn,barData]

theorem turn_data (G : Plane → ℂ) (κ h m : ℝ) (z : Plane) (θ : ℝ) :
    datum G κ h m z (θ+π) = turn (datum G κ h m z θ) := by
  funext k l
  let a := generator G κ h m
  let f := atPoint a k z
  have he : (fun t => f (t+π)) = (fun t => (-1:ℂ)^(k+1)*f t) := by
    funext t
    have ha : a (t+π) = fun p => -a t (-p) := by
      funext p
      simpa only [neg_neg] using reverse_generator G κ h m t (-p)
    unfold f atPoint
    rw [ha,reverse_intercept,iteratedDeriv_fun_neg,iteratedDeriv_comp_neg,neg_neg,
      Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,pow_succ]
    ring
  have hu := iteratedDeriv_comp_add_const (n:=l) (s:=π) (f:=f)
  rw [he] at hu
  change iteratedDeriv l f (θ+π) = (-1:ℂ)^(k+1)*iteratedDeriv l f θ
  rw [← show iteratedDeriv l (fun t => (-1:ℂ)^(k+1)*f t) θ = iteratedDeriv l f (θ+π)
    from congrFun hu θ]
  exact iteratedDeriv_const_mul_field _ _

theorem power_neg (x : AngularJet) (k n r : ℕ) :
    jetPower (-x) k n r = (-1:ℂ)^k*jetPower x k n r := by
  induction k generalizing n r with
  | zero => simp [jetPower]
  | succ k ih =>
    simp only [jetPower,Finset.mul_sum,Pi.neg_apply,ih,pow_succ]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem field_turn (a : GeneratorData) (x : AngularJet) :
    vectorField (turn a) (-x) = -vectorField a x := by
  funext i
  simp only [vectorField,Pi.neg_apply,turn,power_neg,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hp : (-1:ℂ)^k * (-1:ℂ)^k = 1 := by rw [← mul_pow]; simp
  rw [pow_succ]
  linear_combination - (i.2.choose l:ℂ)*a k l*jetPower x k i.1 (i.2-l)/k.factorial * hp

theorem evolve_turn (a : GeneratorData) (x : AngularJet) (t : ℝ) :
    evolve order (vectorField (turn a)) t (-x) = -evolve order (vectorField a) t x := by
  have he : evolvesFrom (vectorField (turn a)) (-x)
      (fun s => -evolve order (vectorField a) s x) := by
    intro s i
    simp only [Pi.neg_apply,field_turn,intervalIntegral.integral_neg]
    rw [evolve_eq (vector_weight a) s x i]
    ring
  exact congrFun (evolve_unique (vector_weight (turn a))
    (X:=fun s => evolve order (vectorField (turn a)) s (-x))
    (fun s i => evolve_eq (vector_weight (turn a)) s _ i) he) t

#print axioms turn_bar
#print axioms turn_data
#print axioms power_neg
#print axioms field_turn
#print axioms evolve_turn
end Helmholtz.P1S5Flow
end
