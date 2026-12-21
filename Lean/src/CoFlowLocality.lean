import CoExcludedJets
import CoGeneratorMap

/-! Lemma 5.9, lines 3184–3186. On the complement of the excluded set the
A and inverse B flows coincide at every angular derivative of a given endpoint. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


def dataAt (a : ℝ → ℝ → ℂ) (z : Plane) (θ : ℝ) : GeneratorData :=
  fun k r ↦ iteratedDeriv r (atPoint a k z) θ

theorem data_agreement {c h m κ θ : ℝ} {r D : ℕ} {q : Plane → ℝ} {G : Plane → ℂ}
    {z : Plane} (hw : AreaWitness c r D q G) (hh : 0 < h) (hc : Real.cos θ ≠ 0)
    (hoff : slopePair h θ (intercept z θ) ∉ tsupport (lineIntegral q)) :
    dataAt (generator G κ h m) z θ = dataAt (flipGen (generator G κ h m)) z θ :=
  funext fun k ↦ funext fun l ↦ generator_jets hw hh hc z hoff k l

theorem real_conjugate_jet (f : ℝ → ℂ) (n : ℕ) :
    iteratedDeriv n (fun x ↦ conj (f x)) = fun x ↦ conj (iteratedDeriv n f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    exact deriv.star (f:=iteratedDeriv n f) (x:=x)

theorem flip_data (a : ℝ → ℝ → ℂ) (z : Plane) (θ : ℝ) :
    dataAt (flipGen a) z θ = -barData (dataAt a z θ) := by
  have hv (k : ℕ) : atPoint (flipGen a) k z = fun t ↦ -conj (atPoint a k z t) := by
    funext t
    unfold atPoint flipGen starGen
    simp only [iteratedDeriv_fun_neg,real_conjugate_jet]
  funext k l
  simp only [dataAt,hv,iteratedDeriv_fun_neg,real_conjugate_jet,Pi.neg_apply,barData]

theorem field_neg (a : GeneratorData) (x : AngularJet) (i : Index) :
    vectorField (-a) x i = -vectorField a x i := by
  simp [vectorField,neg_div,Finset.sum_neg_distrib]

theorem time_reversal (a : GeneratorData) (t : ℝ) (x : AngularJet) :
    evolve order (vectorField (-a)) t x = evolve order (vectorField a) (-t) x := by
  let X := fun s ↦ evolve order (vectorField a) s x
  have he : evolvesFrom (vectorField (-a)) x (fun s ↦ X (-s)) := by
    intro s i
    change evolve order (vectorField a) (-s) x i = _
    rw [evolve_eq (vector_weight a)]
    simp only [field_neg,intervalIntegral.integral_neg]
    have h := intervalIntegral.integral_comp_neg (a:=0) (b:=s)
      (fun u ↦ vectorField a (X u) i)
    rw [neg_zero] at h
    rw [h,intervalIntegral.integral_symm (-s)] <;> rfl
  exact congrFun (evolve_unique (vector_weight (-a)) (X:=fun s ↦
    evolve order (vectorField (-a)) s x) (fun s i ↦ evolve_eq (vector_weight (-a)) s x i) he) t

theorem inverse_by_negation (a : GeneratorData) : action (-a) = (action a).symm :=
  Equiv.ext (fun x ↦ time_reversal a 1 x)

theorem same_action_off_support {c h m κ θ : ℝ} {r D : ℕ}
    {q : Plane → ℝ} {G : Plane → ℂ} {z : Plane} (hw : AreaWitness c r D q G)
    (hh : 0 < h) (hc : Real.cos θ ≠ 0)
    (hoff : slopePair h θ (intercept z θ) ∉ tsupport (lineIntegral q)) :
    let a := dataAt (generator G κ h m) z θ
    action a = (action (barData a)).symm := by
  have ha := data_agreement (κ:=κ) (m:=m) hw hh hc hoff
  rw [flip_data] at ha
  exact (congrArg action ha).trans (inverse_by_negation _)

#print axioms data_agreement
#print axioms real_conjugate_jet
#print axioms flip_data
#print axioms field_neg
#print axioms time_reversal
#print axioms inverse_by_negation
#print axioms same_action_off_support
end Helmholtz.Concentration.MetricPair
end
