import GeRigidBalance

/-!
Lemma 5.3, lines 1572–1581. Classification C.
Endpoint work equals the mixed boundary pairing on one lap.
The minus sign is fixed by p decreasing from +1 to -1.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {b : ℝ} {n m : Index} {U V w : Traces} {X Y : Family}

theorem joint_mixed (hw : ContDiff ℝ 2 (Function.uncurry w)) :
    PhaseLift.Joint (mixed w) :=
  (rate_joint hw).mul ((rate_joint hw).comp continuous_swap)

theorem lap_pairing (h : RayData b n U X) (g : RayData b m V Y)
    (hb : 1 < b) (s : ℝ) :
    let w := difference b n m
    averageIn w U s - averageIn w V s =
      -(∫ u in (0:ℝ)..circulation b, mixed w s (s+u)) := by
  let w := difference b n m
  have hp := zero_lt_one.trans hb
  have hw := PhaseLift.joint_left (joint_mixed (h.gap g hb)) s
  have hc : Continuous (fun u ↦ mixed w s (s+u)) :=
    hw.comp (continuous_const.add continuous_id)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (circulation_pos hp).le (balance_cont h g hb s) (fun u hu ↦ balance_derivative h g hb s hu)
    (hc.intervalIntegrable _ _)
  dsimp only
  rw [hi]
  simp only [balance,lifted_end hp,lifted_start,incidence_zero,incidence_end hp,
    sub_self,mul_zero,sub_zero,zero_sub,neg_neg]

theorem entry_periodic (hb : 0 < b) (n m : Index) (s : ℝ) :
    Function.Periodic (entryRate (difference b n m) s) (circulation b) := by
  intro t
  have he : (fun x ↦ difference b n m x (t+circulation b)) =
      (fun x ↦ difference b n m x t) :=
    funext fun x ↦ periodic_difference hb n m x t
  unfold entryRate
  rw [he]

theorem second_periodic (hb : 0 < b) (n m : Index) (s : ℝ) :
    Function.Periodic (fun t ↦ entryRate (difference b n m) t s) (circulation b) := by
  intro t
  let f := fun x ↦ difference b n m x s
  have hp : Function.Periodic f (circulation b) := by
    intro x
    unfold f
    rw [difference_symmetric _ _ _ (x+circulation b) s,periodic_difference hb n m s x,
      difference_symmetric _ _ _ s x]
  have hu := iteratedDeriv_comp_add_const (n:=1) (s:=circulation b) (f:=f)
  have he : (fun x ↦ f (x + circulation b)) = f := funext hp
  rw [he] at hu
  simpa only [iteratedDeriv_one] using! (congrFun hu t).symm

theorem incoming_identity (h : RayData b n U X) (g : RayData b m V Y)
    (hb : 1 < b) (s : ℝ) :
    let w := difference b n m
    averageIn w U s - averageIn w V s =
      -(∫ t in (0:ℝ)..circulation b, mixed w s t) := by
  let w := difference b n m
  have hp := zero_lt_one.trans hb
  have hh : Function.Periodic (mixed w s) (circulation b) :=
    (entry_periodic hp n m s).mul (second_periodic hp n m s)
  have ht : (∫ u in (0:ℝ)..circulation b, mixed w s (s+u)) =
      ∫ t in (0:ℝ)..circulation b, mixed w s t := by
    have hc := PhaseLift.joint_left (joint_mixed (h.gap g hb)) s
    have he : (fun t ↦ mixed w s (s+t)) = fun t ↦ mixed w s (t+s) := by
      funext t
      rw [add_comm]
    exact (congrArg (fun j ↦ ∫ t in (0:ℝ)..circulation b, j t) he).trans
      (PhaseLift.translated hc hh s)
  exact (lap_pairing h g hb s).trans (congrArg Neg.neg ht)

#print axioms joint_mixed
#print axioms lap_pairing
#print axioms entry_periodic
#print axioms second_periodic
#print axioms incoming_identity
end Helmholtz.Simple.Rigidity
end
