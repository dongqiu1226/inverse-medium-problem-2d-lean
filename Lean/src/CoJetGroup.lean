import CoJetEvolution

/-! Paper equation phaseflow. Uniqueness through every finite order gives a
one-parameter group. Time reversal constructs the inverse rather than assuming it. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


variable {I : Type*} {w : I → ℕ} {F : State I → State I}

def evolvesFrom (F : State I → State I) (x : State I) (X : ℝ → State I) :=
  ∀ t i, X t i = x i + ∫ s in (0:ℝ)..t, F (X s) i

theorem evolve_unique (hf : decreasesWeight w F) {x : State I} {X Y : ℝ → State I}
    (hx : evolvesFrom F x X) (hy : evolvesFrom F x Y) : X = Y := by
  suffices h : ∀ n, ∀ i, w i ≤ n → ∀ t, X t i = Y t i from
    funext (fun t ↦ funext (fun i ↦ h _ i le_rfl t))
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi t
    rw [hx t i,hy t i]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    exact (hf i).locality (x:=X u) (y:=Y u)
      (fun j hj ↦ ih (w j) (hj.trans_le hi) j le_rfl u)

theorem evolve_zero (hf : decreasesWeight w F) (x : State I) : evolve w F 0 x = x := by
  funext i
  rw [evolve_eq hf 0]
  simp

theorem evolve_add (hf : decreasesWeight w F) (x : State I) (s t : ℝ) :
    evolve w F (s+t) x = evolve w F t (evolve w F s x) := by
  have hu : evolvesFrom F (evolve w F s x) (fun u ↦ evolve w F (s+u) x) := by
    intro u i
    have hc := evolve_rhs hf x i
    dsimp only
    rw [evolve_eq hf (s+u) x i,evolve_eq hf s x i]
    have he := intervalIntegral.integral_comp_add_left
      (a:=0) (b:=u) (fun v ↦ F (evolve w F v x) i) s
    simp only [add_zero] at he
    rw [he,add_assoc,intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s (s+u))]
  exact congrFun (evolve_unique hf hu (Y:=fun u ↦ evolve w F u (evolve w F s x))
    (fun u i ↦ evolve_eq hf u _ i)) t

def phaseAction (hf : decreasesWeight w F) (t : ℝ) : Equiv.Perm (State I) where
  toFun := evolve w F t
  invFun := evolve w F (-t)
  left_inv x := by rw [← evolve_add hf,add_neg_cancel,evolve_zero hf]
  right_inv x := by rw [← evolve_add hf,neg_add_cancel,evolve_zero hf]

theorem phase_action_poly (hf : decreasesWeight w F) (t : ℝ) :
    actsPolynomially (phaseAction hf t) :=
  (evolve_triangular hf t).poly

theorem evolve_derivative (hf : decreasesWeight w F) (t : ℝ) (x : State I) (i : I) :
    HasDerivAt (fun s ↦ evolve w F s x i) (F (evolve w F t x) i) t := by
  have hc := evolve_rhs hf x i
  have he : (fun s ↦ evolve w F s x i) =
      fun s ↦ x i + ∫ v in (0:ℝ)..s, F (evolve w F v x) i :=
    funext (fun s ↦ evolve_eq hf s x i)
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

#print axioms evolve_unique
#print axioms evolve_zero
#print axioms evolve_add
#print axioms phase_action_poly
#print axioms evolve_derivative
end Helmholtz.Concentration.MetricPair
end
