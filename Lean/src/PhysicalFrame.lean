import LayerCoordinates

/-!
Appendix A. The local conformal coordinate chart is built from
the actual Hamilton-parametrized curve and the coefficient. The
curvature in the parabolic comparison and the force in the length
identity are linked by the oriented Jacobian of this same chart.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding

def basis (i : Fin 2) : Plane := EuclideanSpace.single i 1
def pair (x y : ℝ) : Plane := x • basis 0 + y • basis 1
def proj (i : Fin 2) : Plane →L[ℝ] ℝ := innerSL ℝ (basis i)

theorem basis_norm (i : Fin 2) : ‖basis i‖ = 1 := by simp [basis]

theorem pair_coordinates (x : Plane) : pair (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> simp [pair,basis]

theorem proj_eval (i : Fin 2) (x : Plane) : proj i x = x i := by
  change inner ℝ (basis i) x = _
  rw [pair_formula]
  fin_cases i <;> simp [basis]

def logFactor (m : Fn) : Scalar := fun x y => Real.log (m (pair x y))/2

def chart (m : Fn) (P : ℝ → ℝ) (X : Family) (θ : Scalar) : Chart where
  X := fun t u => proj 0 (material P X (t,u))
  Y := fun t u => proj 1 (material P X (t,u))
  θ := θ
  «λ₀» := logFactor m

def width (P : ℝ → ℝ) (s : ℝ) := 2*P s

theorem actual_scale {m : Fn} {C : ℝ} (hm : Coefficient m C)
    (P : ℝ → ℝ) (X : Family) (θ : Scalar) (t u : ℝ) :
    (chart m P X θ).scale t u ^ 2 = m (X t (P t*u)) := by
  simp only [Chart.scale,Chart.eval,chart,logFactor,proj_eval,pair_coordinates,material]
  rw [sq,← Real.exp_add,add_halves,Real.exp_log (hm.pos _)]

variable {m : Fn} {P : ℝ → ℝ} {X p : Family} {R t u C : ℝ} {F V B : ℝ → Plane}
  {θ a k : Scalar}

theorem actual_component (h : Motion m R P X p t F V B) (i : Fin 2) (u : ℝ) :
    U (fun τ s => proj i (material P X (τ,s))) t u = materialTangent m P X p u t i ∧
    T (fun τ s => proj i (material P X (τ,s))) t u = V (P t*u) i := by
  have hu : HasDerivAt (fun z => material P X (t,z)) (materialTangent m P X p u t) u := by
    have hv := (h.loop.dx (P t*u)).scomp u ((hasDerivAt_id' u).const_mul (P t))
    convert! hv using 1 <;> simp only [material, Function.comp_def,materialTangent,
      position,smul_smul,mul_one] <;> congr 1 <;> ring
  have h₀ := ((proj i).hasFDerivAt.comp_hasDerivAt u hu).deriv
  have h₁ := ((proj i).hasFDerivAt.comp_hasDerivAt t (h.dxTime u)).deriv
  rw [proj_eval] at h₀ h₁
  exact ⟨h₀,h₁⟩

theorem actual_determinant (h : Motion m R P X p t F V B)
    (ha : Moving (chart m P X θ) (width P) a k t u) (hm : Coefficient m C) :
    m (X t (P t*u))*wedge (materialTangent m P X p u t) (V (P t*u)) =
      2*P t*k t u := by
  have hj := ha.frame.jacobian
  rw [actual_scale hm] at hj
  have h₀ := actual_component h 0 u
  have h₁ := actual_component h 1 u
  change m (X t (P t*u)) *
    (U (fun τ s => proj 0 (material P X (τ,s))) t u *
      T (fun τ s => proj 1 (material P X (τ,s))) t u -
      U (fun τ s => proj 1 (material P X (τ,s))) t u *
      T (fun τ s => proj 0 (material P X (τ,s))) t u) = _ at hj
  rw [h₀.1,h₁.2,h₁.1,h₀.2] at hj
  exact hj

theorem wedge_motion (p f : Plane) (a b c : ℝ) :
    wedge (a • p) (b • f + c • p) = a*b*wedge p f := by
  simp only [wedge,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  ring

theorem signed_force (h : Motion m R P X p t F V B)
    (ha : Moving (chart m P X θ) (width P) a k t u) (hm : Coefficient m C) :
    wedge (p t (P t*u)) (F (P t*u)) = 2*m (X t (P t*u))*k t u := by
  have hj := actual_determinant h ha hm
  have hp := hm.pos (X t (P t*u))
  have hw := h.loop.period
  obtain ⟨b,hb⟩ := h.speed (P t*u)
  rw [materialTangent,position,hb,wedge_motion] at hj
  have he : m (X t (P t*u)) * ((2*P t/m (X t (P t*u))) *
      (1/(2*m (X t (P t*u))))*wedge (p t (P t*u)) (F (P t*u))) =
      (P t/m (X t (P t*u)))*wedge (p t (P t*u)) (F (P t*u)) := by
    field_simp
    <;> ring
  rw [he] at hj
  apply mul_left_cancel₀ (div_pos hw hp).ne'
  rw [hj]
  field_simp
  <;> ring

theorem curvature_force (h : Motion m R P X p t F V B)
    (ha : Moving (chart m P X θ) (width P) a k t u) (hm : Coefficient m C) :
    bend m (X t (P t*u)) (F (P t*u)) = k t u ^ 2 := by
  have he := wedge_square (p t (P t*u)) (F (P t*u))
  rw [signed_force h ha hm,h.loop.shell,loop_normal hm h.loop] at he
  have hp := hm.pos (X t (P t*u))
  rw [bend,div_eq_iff (by positivity)]
  apply mul_left_cancel₀ hp.ne'
  linarith

theorem periodic_lower {f : ℝ → ℝ} {c : ℝ} (hp : Function.Periodic f 1)
    (h : ∀ x ∈ Icc 0 1, c ≤ f x) (u : ℝ) : c ≤ f u := by
  have h₀ : Function.Periodic f (⌊u⌋:ℝ) := by simpa [zsmul_eq_mul] using hp.zsmul ⌊u⌋
  have h₁ : f u = f (Int.fract u) := by
    simpa only [Int.fract,sub_add_cancel] using h₀ (u-(⌊u⌋:ℝ))
  rw [h₁]
  exact h _ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

#print axioms basis_norm
#print axioms pair_coordinates
#print axioms proj_eval
#print axioms actual_scale
#print axioms actual_component
#print axioms actual_determinant
#print axioms wedge_motion
#print axioms signed_force
#print axioms curvature_force
#print axioms periodic_lower

end Helmholtz.Concentration.Shortening.Rounding
end
