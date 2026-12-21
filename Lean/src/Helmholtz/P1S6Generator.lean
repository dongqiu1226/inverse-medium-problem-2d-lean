import Helmholtz.P1HSIdeal
import Helmholtz.P1AngularJets

/-! Section 6, lines 2489–2510 and 2559–2583, C.
The incoming and outgoing Green identities on a dense collection of incident
fields suffice for the logarithmic derivative and unitarity. Surjectivity is
proved directly from the HS norm, avoiding a Fredholm alternative premise. -/

noncomputable section
open ContinuousLinearMap Helmholtz.Scattering MeasureTheory Filter
open scoped InnerProduct Topology
namespace Helmholtz.Instability.P1HS
variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (b : HilbertBasis ι ℂ X)

theorem defect (S : X →L[ℂ] X) (hs : star S * S = 1) (x : X) :
    ‖(1 - S * star S) x‖ ^ 2 =
      ‖(S - 1) x‖ ^ 2 - ‖(star (S - 1)) x‖ ^ 2 := by
  let D := 1 - S * star S
  let U := S - 1
  have h : star D * D = star U * U - U * star U := by
    have he : (S * star S) * (S * star S) = S * star S := by
      rw [← mul_assoc, mul_assoc S (star S) S, hs, mul_one]
    unfold D U
    simp only [star_sub, star_one, star_mul, star_star, sub_mul, mul_sub,
      one_mul, mul_one, he, hs]
    abel
  have e : inner ℂ (D x) (D x) = inner ℂ (U x) (U x) -
      inner ℂ ((star U) x) ((star U) x) := by
    have a := congrArg (fun T : X →L[ℂ] X => inner ℂ x (T x)) h
    change inner ℂ x ((D†) (D x)) = inner ℂ x ((U†) (U x) - U ((U†) x)) at a
    rw [inner_sub_right, adjoint_inner_right, adjoint_inner_right, ← adjoint_inner_left U ((U†) x) x] at a
    exact a
  simp_rw [inner_self_eq_norm_sq_to_K] at e
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_pow]
  exact e

theorem onto {S : X →L[ℂ] X} (hs : star S * S = 1)
    {v : Columns ι X} (hv : includeHS b v = S - 1) : S * star S = 1 := by
  have h := columns_energy b v
  rw [hv] at h
  have hd : HasSum (fun i => ‖(1 - S * star S) (b i)‖ ^ 2) 0 := by
    simp_rw [defect S hs, star_eq_adjoint]
    simpa only [sub_self, Pi.sub_apply] using h.sub (hs_adjoint b b (S - 1) h)
  have hD : 1 - S * star S = 0 := by
    apply eq_of_columns b
    intro i
    have hh := sum_le_hasSum ({i} : Finset ι) (fun j _ => sq_nonneg _) hd
    simp only [Finset.sum_singleton] at hh
    have hz := le_antisymm hh (sq_nonneg _)
    simpa using hz
  exact (sub_eq_zero.mp hD).symm

omit [CompleteSpace X] in
theorem weak_ext {D : Type*} {g : D → X} (hd : DenseRange g)
    (A B : X →L[ℂ] X)
    (h : ∀ i j, inner ℂ (g i) (A (g j)) = inner ℂ (g i) (B (g j))) : A = B := by
  apply ContinuousLinearMap.ext
  refine congrFun (hd.equalizer A.continuous B.continuous ?_)
  funext j
  apply ext_inner_left ℂ
  exact congrFun (hd.equalizer (g := fun x => inner ℂ x (A (g j)))
    (h := fun x => inner ℂ x (B (g j))) (by fun_prop) (by fun_prop)
    (funext fun i => h i j))

theorem green_unitary {D : Type*} {g : D → X} (hd : DenseRange g)
    {S : X →L[ℂ] X} {v : Columns ι X} (hv : includeHS b v = S - 1)
    (h : ∀ i j, inner ℂ (S (g i)) (S (g j)) = inner ℂ (g i) (g j)) :
    star S * S = 1 ∧ S * star S = 1 := by
  have hs : star S * S = 1 := by
    apply weak_ext hd
    intro i j
    change inner ℂ (g i) ((S†) (S (g j))) = inner ℂ (g i) (g j)
    rw [adjoint_inner_right]
    exact h i j
  exact ⟨hs, onto b hs hv⟩

theorem flux_normalization {k : ℝ} (hk : 0 < k) {α : ℂ} (ha : ‖α‖ ^ 2 = 2 * Real.pi / k)
    {u v : ℂ} (h : 2 * Complex.I * (k:ℂ) * (‖α‖:ℂ)^2 * u = -(k:ℂ)^2 * v) :
    u = (Complex.I * (k:ℂ)^2 / (4 * (Real.pi:ℂ))) * v := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← Complex.ofReal_pow, ha] at h
  push_cast at h
  have h' : 4 * Complex.I * (Real.pi:ℂ) * u = -(k:ℂ)^2 * v := by
    rw [← h]
    field_simp
    ring
  apply mul_left_cancel₀ (show 4 * Complex.I * (Real.pi:ℂ) ≠ 0 by simp [hp])
  rw [h']
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem green_generator {D : Type*} {g : D → X} (hd : DenseRange g)
    {k : ℝ} (hk : 0 < k) {α : ℂ} (ha : ‖α‖ ^ 2 = 2 * Real.pi / k)
    (S dS : X →L[ℂ] X) (V : X →L[ℂ] Y) (Q : Y →L[ℂ] Y)
    (h : ∀ i j, 2 * Complex.I * (k:ℂ) * (‖α‖:ℂ)^2 * inner ℂ (S (g i)) (dS (g j)) =
      -(k:ℂ)^2 * inner ℂ (V (g i)) (Q (V (g j)))) :
    star S * dS = (Complex.I * (k:ℂ)^2 / (4 * (Real.pi:ℂ))) •
      (V† ∘L (Q ∘L V)) := by
  apply weak_ext hd
  intro i j
  change inner ℂ (g i) ((S†) (dS (g j))) = inner ℂ (g i)
    ((Complex.I * (k:ℂ)^2 / (4 * (Real.pi:ℂ))) • ((V†) (Q (V (g j)))))
  rw [adjoint_inner_right, inner_smul_right, adjoint_inner_right]
  exact flux_normalization hk ha (h i j)

#print axioms defect
#print axioms onto
#print axioms weak_ext
#print axioms green_unitary
#print axioms flux_normalization
#print axioms green_generator
end Helmholtz.Instability.P1HS

