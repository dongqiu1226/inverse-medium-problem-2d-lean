import CoPolynomialExtension

/-! Paper 3030–3035. The addition law and the square root follow on a
product of complex coordinate spaces from local nilpotence on coordinates. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


variable {I : Type*}

abbrev State (I : Type*) := I → ℂ

def polyPath (g : ℂ → State I) := ∀ i, isPolynomial (fun t ↦ g t i)

def actsPolynomially (T : State I → State I) :=
  ∀ g, polyPath g → polyPath (fun t ↦ T (g t))

def killed (T : State I → State I) (N : I → ℕ) :=
  ∀ i, ((diffOp T)^[N i+1]) (fun x ↦ x i) = 0

def orbit (T : State I → State I) (N : I → ℕ) (t : ℂ) (x : State I) : State I :=
  fun i ↦ (interpolant T (fun y ↦ y i) x (N i)).eval t

variable {T : State I → State I} {N : I → ℕ}

theorem orbit_nat (hk : killed T N) (x : State I) (n : ℕ) :
    orbit T N n x = (T^[n]) x := by
  funext i
  exact newton_orbit _ _ _ (hk i) x n

theorem orbit_poly (T : State I → State I) (N : I → ℕ) (x : State I) :
    polyPath (fun t ↦ orbit T N t x) :=
  fun i ↦ ⟨interpolant T (fun y ↦ y i) x (N i),fun _ ↦ rfl⟩

theorem actsPolynomially.iterate (hp : actsPolynomially T) (n : ℕ) :
    actsPolynomially (T^[n]) := by
  induction n with
  | zero => exact fun _ hg ↦ hg
  | succ n ih =>
    intro g hg
    simp only [Function.iterate_succ_apply']
    exact hp _ (ih _ hg)

theorem orbit_add_nat (hp : actsPolynomially T) (hk : killed T N)
    (x : State I) (n : ℕ) (s : ℂ) :
    orbit T N (n+s) x = (T^[n]) (orbit T N s x) := by
  funext i
  have hl := (orbit_poly T N x i).comp ((isPolynomial.const (n:ℂ)).add
    isPolynomial.identity)
  have hr := hp.iterate n _ (orbit_poly T N x) i
  refine congrFun (hl.ext_nat hr ?_) s
  intro j
  change orbit T N ((n:ℂ)+j) x i = (T^[n]) (orbit T N j x) i
  rw [← Nat.cast_add,orbit_nat hk,orbit_nat hk,Function.iterate_add_apply]

theorem orbit_add (hp : actsPolynomially T) (hk : killed T N)
    (x : State I) (t s : ℂ) :
    orbit T N (t+s) x = orbit T N t (orbit T N s x) := by
  funext i
  have hl := (orbit_poly T N x i).comp
    (isPolynomial.identity.add (isPolynomial.const s))
  have hr := orbit_poly T N (orbit T N s x) i
  refine congrFun (hl.ext_nat hr ?_) t
  intro j
  change orbit T N ((j:ℂ)+s) x i = orbit T N j (orbit T N s x) i
  rw [orbit_add_nat hp hk,orbit_nat hk]

theorem orbit_zero (T : State I → State I) (N : I → ℕ) (x : State I) :
    orbit T N 0 x = x := by
  funext i
  exact interpolant_zero _ _ _ _

theorem orbit_equiv (hp : actsPolynomially T) (hk : killed T N) (t : ℂ) :
    Function.LeftInverse (orbit T N (-t)) (orbit T N t) ∧
    Function.RightInverse (orbit T N (-t)) (orbit T N t) := by
  constructor <;> intro x <;> rw [← orbit_add hp hk] <;> simp [orbit_zero]

theorem orbit_half (hp : actsPolynomially T) (hk : killed T N) (x : State I) :
    orbit T N (1/2) (orbit T N (1/2) x) = T x := by
  rw [← orbit_add hp hk,show (1:ℂ)/2+1/2 = (↑(1:ℕ):ℂ) by norm_num,orbit_nat hk]
  rfl

#print axioms orbit_nat
#print axioms orbit_poly
#print axioms actsPolynomially.iterate
#print axioms orbit_add_nat
#print axioms orbit_add
#print axioms orbit_zero
#print axioms orbit_equiv
#print axioms orbit_half
end Helmholtz.Concentration.MetricPair
end
