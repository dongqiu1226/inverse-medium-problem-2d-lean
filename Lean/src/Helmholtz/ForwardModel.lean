import Helmholtz.ProfileIdentity

/-! Lines 138–165. Fix the forward model and the convention for angular
data. This treats classical C² solutions. The uniqueness below is solely
uniqueness of the far-field coefficient of a fixed scattered solution. -/
noncomputable section
open Set Filter MeasureTheory Helmholtz.Data Helmholtz.Nontrapping
open scoped Topology
namespace Helmholtz.Acoustic

def direction (θ : ℝ) : Helmholtz.Data.Plane := chart.symm (Complex.exp ((θ : ℂ) * Complex.I))

theorem unit_direction (θ : ℝ) : ‖direction θ‖ = 1 := by
  simp [direction, Complex.norm_exp, Complex.mul_re]

def incident (k θ : ℝ) (x : Helmholtz.Data.Plane) : ℂ :=
  Complex.exp (Complex.I * k * (inner ℝ x (direction θ) : ℂ))

def axis (i : Fin 2) : Helmholtz.Data.Plane := EuclideanSpace.basisFun (Fin 2) ℝ i

def laplacian (u : Helmholtz.Data.Plane → ℂ) (x : Helmholtz.Data.Plane) : ℂ :=
  ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ u y (axis i)) x (axis i)

def outgoing (k : ℝ) (v : Helmholtz.Data.Plane → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ,
    Real.sqrt r * ‖fderiv ℝ v (r • direction θ) (direction θ) -
      Complex.I * k * v (r • direction θ)‖ < ε

def solution (n : Medium) (k θ : ℝ) (v : Helmholtz.Data.Plane → ℂ) : Prop :=
  let u := incident k θ + v
  ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ outgoing k v ∧
    ∀ x : Helmholtz.Data.Plane, laplacian u x + (k : ℂ)^2 * ↑(n.n x) * u x = 0

def demodulated (k : ℝ) (v : Helmholtz.Data.Plane → ℂ) (θ r : ℝ) : ℂ :=
  (Real.sqrt r : ℂ) * Complex.exp (-Complex.I * k * r) * v (r • direction θ)

def expansion (k : ℝ) (v : Helmholtz.Data.Plane → ℂ) (p : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ,
    ‖demodulated k v θ r - p θ‖ ≤ C * r⁻¹

theorem coefficient_limit {k : ℝ} {v : Helmholtz.Data.Plane → ℂ} {p : ℝ → ℂ}
    (h : expansion k v p) (θ : ℝ) :
    Tendsto (demodulated k v θ) atTop (𝓝 (p θ)) := by
  obtain ⟨C, _, est⟩ := h
  have hlim : Tendsto (fun r : ℝ => C * r⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [est, hlim.eventually (gt_mem_nhds hε)] with r hr hr'
  rw [dist_eq_norm]
  exact (hr θ).trans_lt hr'

theorem coefficient_unique {k : ℝ} {v : Helmholtz.Data.Plane → ℂ} {p q : ℝ → ℂ}
    (hp : expansion k v p) (hq : expansion k v q) : p = q := by
  funext θ
  exact tendsto_nhds_unique (coefficient_limit hp θ) (coefficient_limit hq θ)

/-- First angle is observation, second is incidence. The representative
is compared to the pattern in arc length measure in both variables. -/
def represents (k : ℝ) (v : ℝ → Helmholtz.Data.Plane → ℂ) (P : Pattern) : Prop :=
  ∃ p : ℝ × ℝ → ℂ, (∀ θ, expansion k (v θ) (fun t => p (t,θ))) ∧
    p =ᵐ[arcPair] (P : ℝ × ℝ → ℂ)

theorem pattern_unique {k : ℝ} {v : ℝ → Helmholtz.Data.Plane → ℂ} {P Q : Pattern}
    (hP : represents k v P) (hQ : represents k v Q) : P = Q := by
  obtain ⟨p, hp, he⟩ := hP
  obtain ⟨q, hq, he'⟩ := hQ
  have h : p = q := by
    funext z
    exact congrFun (coefficient_unique (hp z.2) (hq z.2)) z.1
  subst q
  exact Lp.ext (he.symm.trans he')

def ForwardProblem (S : Set Medium) (F : Forward) : Prop :=
  ∀ n ∈ S, ∀ k : ℝ, 0 < k → ∃ v : ℝ → Helmholtz.Data.Plane → ℂ,
    (∀ θ, solution n k θ (v θ)) ∧ represents k v (F n k)

theorem forward_unique {S : Set Medium} {F G : Forward}
    (hF : ForwardProblem S F) (hG : ForwardProblem S G)
    (rellich : ∀ n ∈ S, ∀ k : ℝ, 0 < k → ∀ θ v w,
      solution n k θ v → solution n k θ w → v = w) :
    ∀ n ∈ S, ∀ k : ℝ, 0 < k → F n k = G n k := by
  intro n hn k hk
  obtain ⟨v, hv, hp⟩ := hF n hn k hk
  obtain ⟨w, hw, hq⟩ := hG n hn k hk
  have he : v = w := funext fun θ => rellich n hn k hk θ _ _ (hv θ) (hw θ)
  subst w
  exact pattern_unique hp hq

#print axioms unit_direction
#print axioms coefficient_limit
#print axioms coefficient_unique
#print axioms pattern_unique
#print axioms forward_unique

end Helmholtz.Acoustic
end
