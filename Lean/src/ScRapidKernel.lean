import ScKernelLift

/-!
Lemma 4.2, lines 893–896. Pass from a full family of L² gains
to the kernel on the physical plane. The power requested at
the input is 3(M+k+l+2) for row orders k and l. This avoids
the need to postulate a gain in a stronger Sobolev norm.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {J : Op} {h M K C : ℝ} {m : ℕ}

theorem interpolation_power (hh : 0 < h) {A : ℝ}
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J)
    (hu : ‖J‖ ≤ 1) {B : Op} (hb : ‖B‖ ≤ K)
    (hc : ‖sandwiched J B‖ ≤ C * h^(3*A)) (u v : Signal) :
    ‖inner ℂ (J u) (B (J v))‖ ≤ (2*K+C)*h^A*‖u‖*‖v‖ := by
  have hp : 0 < h^A := by positivity
  refine (interpolation_cost hp hj hu B u v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hp.le)
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _))).trans_eq ?_
  rw [show (3:ℝ)*A = A*((3:ℕ):ℝ) by push_cast; ring,
    Real.rpow_mul hh.le,Real.rpow_natCast]
  field_simp

theorem lifted_pair (hh : 0 < h) {k l : ℕ} {D F : ℝ}
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J)
    (hu : ‖J‖ ≤ 1) {B : Op} (hb : ‖B‖ ≤ K) (hc : 0 ≤ C)
    (hl : ‖sandwiched J B‖ ≤ C * h^(3*(M + ((k+l+2:ℕ):ℝ))))
    {u v : Signal} (ha : ‖u‖ ≤ D*(h⁻¹)^(k+1)) (hd : ‖v‖ ≤ F*(h⁻¹)^(l+1)) :
    ‖inner ℂ (J u) (B (J v))‖ ≤ (2*K+C)*D*F*h^M := by
  have hK := (norm_nonneg _).trans hb
  have hD := (norm_nonneg _).trans ha
  refine (interpolation_power hh hj hu hb hl u v).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hd
    (norm_nonneg _) (mul_nonneg (by positivity) hD)).trans_eq ?_
  rw [Real.rpow_add hh,Real.rpow_natCast,
    show k+l+2 = (k+1)+(l+1) by omega,pow_add,inv_pow,inv_pow]
  field_simp

theorem lifted_kernel (hh : 0 < h)
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J)
    (hu : ‖J‖ ≤ 1) {B : Op} (hb : ‖B‖ ≤ K) (hc : 0 ≤ C)
    (hl : ‖sandwiched J B‖ ≤ C * h^(3*(M+2)))
    {q : Plane → Signal} (hq : ∀ x, ‖q x‖ ≤ sourceCost 1 * h⁻¹)
    (x y : Plane) :
    ‖weightedKernel J B q x y‖ ≤ (2*K+C) * (sourceCost 1)^2 * h^M := by
  rw [sq (sourceCost _),← mul_assoc]
  exact lifted_pair hh (k := 0) (l := 0) hj hu hb hc (M := M)
    (by simpa using hl) (by simpa using hq x) (by simpa using hq y)

def UniformRapid {ι : Type*} (s : ι → ℝ → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
    ∀ i : ι, ∀ h : ℝ, 0 < h → h < H → s i h ≤ C*h^M

theorem separated_kernel {ι : Type*} {m : ℕ}
    (J : ι → ℝ → Op) (q : ι → ℝ → Plane → Signal) (B : ι → ℝ → Op)
    {K H : ℝ} (hk : 0 < K) (hH : 0 < H)
    (hj : ∀ i h, 0 < h → h < H → ‖J i h‖ ≤ 1 ∧
      Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) (J i h) ∧
      (∀ x, ‖q i h x‖ ≤ sourceCost 1 * h⁻¹) ∧ ‖B i h‖ ≤ K)
    (hl : UniformRapid (fun i h ↦ ‖sandwiched (J i h) (B i h)‖)) :
    UniformRapid (fun z : ι × Plane × Plane ↦ fun h ↦
      ‖weightedKernel (J z.1 h) (B z.1 h) (q z.1 h) z.2.1 z.2.2‖) := by
  intro M hm
  obtain ⟨C,H',hc,hh',hgain⟩ := hl (3*(M+2)) (by positivity)
  refine ⟨(2*K+C)*(sourceCost 1)^2+1,min H H',by positivity,by positivity,?_⟩
  rintro ⟨i,x,y⟩ h hh hs
  obtain ⟨ha,hb,hq,hd⟩ := hj i h hh (lt_min_iff.mp hs).1
  exact (lifted_kernel hh hb ha hd hc.le
    (hgain i h hh (lt_min_iff.mp hs).2) hq x y).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

#print axioms interpolation_power
#print axioms lifted_pair
#print axioms lifted_kernel
#print axioms separated_kernel

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
