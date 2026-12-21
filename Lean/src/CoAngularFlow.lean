import CoAngularPower

/-! Paper 3021–3027. The generator data are derivatives at real arguments only.
The finite formal flow is triangular and commutes with conjugation of generators. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


def vectorField (a : GeneratorData) (x : AngularJet) (i : Index) : ℂ :=
  ∑ k ∈ Finset.range (i.1+1), ∑ l ∈ Finset.range (i.2+1),
    ((i.2.choose l : ℂ) * a k l / k.factorial) * jetPower x k i.1 (i.2-l)

def barData (a : GeneratorData) : GeneratorData := fun k l ↦ conj (a k l)

theorem vector_weight (a : GeneratorData) : decreasesWeight order (vectorField a) := by
  intro i
  unfold vectorField
  apply Weighted.sum
  intro k _
  apply Weighted.sum
  intro l _
  exact (power_weight k i.1 (i.2-l)).scale _

theorem vector_star (a : GeneratorData) (x : AngularJet) :
    reflect (vectorField a x) = vectorField (barData a) (reflect x) := by
  funext i
  change conj (vectorField a x i) = _
  simp only [vectorField,barData,map_sum,map_mul,map_div₀,map_natCast,power_star]

def action (a : GeneratorData) := phaseAction (vector_weight a) 1

theorem interval_star (f : ℝ → ℂ) (t : ℝ) :
    conj (∫ s in (0:ℝ)..t, f s) = ∫ s in (0:ℝ)..t, conj (f s) := by
  simp only [intervalIntegral,map_sub,integral_conj]

theorem action_star (a : GeneratorData) (x : AngularJet) :
    reflect (action a x) = action (barData a) (reflect x) := by
  let X := fun t ↦ evolve order (vectorField a) t x
  have he : evolvesFrom (vectorField (barData a)) (reflect x)
      (fun t ↦ reflect (X t)) := by
    intro t i
    change conj (evolve order (vectorField a) t x i) = conj (x i) + _
    rw [evolve_eq (vector_weight a), map_add]
    congr 1
    rw [interval_star]
    apply intervalIntegral.integral_congr
    intro s _
    exact congrFun (vector_star a (X s)) i
  exact congrFun (evolve_unique (vector_weight (barData a)) he
    (Y:=fun t ↦ evolve order (vectorField (barData a)) t (reflect x))
    (fun t i ↦ evolve_eq (vector_weight (barData a)) t _ i)) 1

theorem action_tri (a : GeneratorData) : triangular order (action a) :=
  evolve_triangular (vector_weight a) 1

theorem inverse_tri (a : GeneratorData) : triangular order (action a).symm :=
  evolve_triangular (vector_weight a) (-1)

theorem first_vector (a : GeneratorData) (x : AngularJet) (r : ℕ) :
    vectorField a x (0,r) = a 0 r := by
  simp only [vectorField,zero_add,Finset.sum_range_one]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp [jetPower]
  intro l hl hne
  have hlt : 0 < r-l := by have := Finset.mem_range.mp hl; omega
  simp [jetPower,hlt.ne']

theorem first_action (a : GeneratorData) (x : AngularJet) (r : ℕ) :
    action a x (0,r) = x (0,r) + a 0 r := by
  change evolve order (vectorField a) 1 x (0,r) = _
  rw [evolve_eq (vector_weight a)]
  simp [first_vector]

#print axioms vector_weight
#print axioms vector_star
#print axioms interval_star
#print axioms action_star
#print axioms action_tri
#print axioms inverse_tri
#print axioms first_vector
#print axioms first_action
end Helmholtz.Concentration.MetricPair
end
