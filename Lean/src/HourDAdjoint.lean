import HourDCompactTest
import HourDPositive

/-!
The negative-time diagonal identity is preserved by the full mask,
including its spatial multiplication term. The latter is not a
function kernel. We retain it as a point evaluation and exchange
only absolutely integrable compact density terms.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open Helmholtz.Paper.SmoothRows
open Helmholtz.Direct.Cut
namespace Helmholtz.HourD

variable {K : Kernel} {u v : Plane → ℂ}

theorem compact_exchange (hu : Continuous u) (hs : HasCompactSupport u)
    (hv : Continuous v) (ht : HasCompactSupport v) (hk : Continuous (Function.uncurry K)) :
    (∫ y, u y * ∫ z, v z * K y z) = ∫ z, v z * ∫ y, u y * K y z := by
  let G (y z : Plane) := u y * (v z * K y z)
  have hc : Continuous (Function.uncurry G) :=
    (hu.comp continuous_fst).mul ((hv.comp continuous_snd).mul hk)
  have hp : HasCompactSupport (Function.uncurry G) := by
    refine (IsCompact.prod hs ht).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal ?_ ((isClosed_tsupport u).prod (isClosed_tsupport v)))
    rintro ⟨y,z⟩ hy
    exact ⟨subset_closure (fun h => hy (by simp [Function.uncurry,G,show u y = 0 from h])),
      subset_closure (fun h => hy (by simp [Function.uncurry,G,show v z = 0 from h]))⟩
  simp_rw [← integral_const_mul]
  apply (integral_integral_swap_of_hasCompactSupport (μ := volume) (ν := volume) hc hp).trans
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with y
  exact mul_left_comm _ _ _

theorem exchange_test (hu : Continuous u) (hs : HasCompactSupport u)
    (hv : Continuous v) (ht : HasCompactSupport v) (hk : Continuous (Function.uncurry K))
    (x y : Plane) (a b : ℂ) :
    evaluateRow x a u (fun z => evaluateRow y b v (K z)) =
      evaluateRow y b v (fun w => evaluateRow x a u (fun z => K z w)) := by
  have hi (u v : Plane → ℂ) (hu : Continuous u) (hs : HasCompactSupport u)
      (hv : Continuous v) (ht : HasCompactSupport v) (K : Kernel)
      (hk : Continuous (Function.uncurry K)) (y : Plane) (b : ℂ) :
      (∫ z, u z * evaluateRow y b v (K z)) =
        b*(∫ z, u z*K z y) + ∫ z, u z * ∫ w, v w*K z w := by
    have h₁ := compact_integrable hu hs (u := fun z => b*K z y)
      (continuous_const.mul (hk.comp (continuous_id.prodMk continuous_const)))
    have h₂ := compact_integrable hu hs (integrated_cont hv ht hk)
    simp only [evaluateRow,mul_add]
    rw [integral_add h₁ h₂,← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)
  change a * evaluateRow y b v (K x) + (∫ z, u z*evaluateRow y b v (K z)) =
    b * evaluateRow x a u (fun z => K z y) +
      ∫ w, v w * evaluateRow x a u (fun z => K z w)
  rw [hi u v hu hs hv ht K hk y b,hi v u hv ht hu hs (fun w z => K z w)
    (hk.comp continuous_swap) x a,compact_exchange hu hs hv ht hk]
  unfold evaluateRow
  ring

theorem conjugate_test (x : Plane) (a : ℝ) (g w : Plane → ℂ) :
    conj (evaluateRow x (a:ℂ) g w) = evaluateRow x (a:ℂ)
      (fun z => conj (g z)) (fun z => conj (w z)) := by
  simp only [evaluateRow,map_add,map_mul,Complex.conj_ofReal,← integral_conj]

theorem localized_adjoint {U : Evol} {κ : Kernel} {A : Mask} {x : Plane}
    {h : ℝ} {S : Set Plane} (ha : GoodRow h κ A x S) (hc : kernelCont U)
    (hu : ∀ t y z, U (-t) y z = conj (U t z y)) (t : ℝ) :
    localized h κ A U (-t) x x = conj (localized h κ A U t x x) := by
  let g := left h κ A.2 x
  let v (z : Plane) := conj (g z)
  let a := (A.1 x:ℂ)
  have he := exchange_test (K := U (-t)) ha.2.1 ha.2.2.1
    (v := v) ha.2.1.star (conj_compact ha.2.2.1)
    (hc.comp (continuous_const.prodMk continuous_id)) x x a a
  refine he.symm.trans ?_
  change evaluateRow x (A.1 x:ℂ) g (fun y => evaluateRow x (A.1 x:ℂ) v (U (-t) y)) =
    conj (evaluateRow x (A.1 x:ℂ) v (fun z =>
      evaluateRow x (A.1 x:ℂ) g (fun y => U t y z)))
  have hu' (y : Plane) : U (-t) y = fun z => conj (U t z y) := funext (hu t y)
  simp only [conjugate_test,hu',v,starRingEnd_self_apply]

theorem localized_integrable {U : Evol} {κ : Kernel} {A : Mask} {x : Plane}
    {h : ℝ} {S : Set Plane} {ω : ℝ → ℝ} (ha : GoodRow h κ A x S)
    (hc : kernelCont U) (hw : Continuous ω) (E T : ℝ) :
    IntervalIntegrable (fun t => timeWeight h E ω t*localized h κ A U t x x)
      volume (-T) T := by
  have hm : Continuous (timeWeight h E ω) := by unfold timeWeight; fun_prop
  exact (hm.mul (localized_cont ha ha hc)).intervalIntegrable _ _

#print axioms compact_exchange
#print axioms localized_adjoint
#print axioms localized_integrable
end Helmholtz.HourD
end
