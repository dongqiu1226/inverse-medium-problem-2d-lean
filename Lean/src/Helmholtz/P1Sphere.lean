import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-! Section 6, lines 2390–2420, C. The local half-turn estimate for
a compact spectral cutoff on the sphere. The proof works with an arbitrary
finite set of the active modes and the constants are independent of its size. -/
noncomputable section
open Set
namespace Helmholtz.Instability.P1Sphere

def freq (l : ℕ) : ℝ := l+1/2

def weight (l : ℕ) (ν t : ℝ) :=
  Complex.exp (-Complex.I * ((t*ν+(Real.pi-t)*freq l:ℝ):ℂ))

theorem weight_unit (l : ℕ) (ν t : ℝ) : ‖weight l ν t‖ = 1 := by
  rw [weight,Complex.norm_exp]
  simp

theorem weight_deriv (l : ℕ) (ν t : ℝ) :
    HasDerivAt (weight l ν)
      (Complex.I * weight l ν t * ((freq l:ℂ)-(ν:ℂ))) t := by
  have h := (((((hasDerivAt_id' t).mul_const ν).add
      (((hasDerivAt_id' t).const_sub Real.pi).mul_const (freq l))).ofReal_comp).const_mul
      (-Complex.I)).cexp
  convert h using 1
  · rfl
  simp only [weight,Pi.add_apply]
  push_cast
  ring

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  (s : Finset ι) (b : ι → X) (deg : ι → ℕ) (χ : ι → ℂ)

def project (x : X) := ∑ i ∈ s, (χ i * inner ℂ (b i) x) • b i

def wave (ν t : ℝ) (x : X) :=
  ∑ i ∈ s, (weight (deg i) ν t * χ i * inner ℂ (b i) x) • b i

theorem wave_sub (ν t : ℝ) (x y : X) : wave s b deg χ ν t (x-y) =
    wave s b deg χ ν t x - wave s b deg χ ν t y := by
  simp [wave,inner_sub_right,mul_sub,sub_smul,Finset.sum_sub_distrib]

theorem project_bound (hb : Orthonormal ℂ b) (hχ : ∀ i ∈ s, ‖χ i‖ ≤ 1) (x : X) :
    ‖project s b χ x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  let a : ι → ℂ := fun i => χ i * inner ℂ (b i) x
  have he : ‖project s b χ x‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ X,project,hb.inner_sum a a,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.conj_mul',← Complex.ofReal_pow]
  rw [he]
  refine (Finset.sum_le_sum ?_).trans (hb.sum_inner_products_le (s := s) x)
  intro i hi
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold a
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hχ i hi) (norm_nonneg _)).trans_eq (one_mul _)

theorem wave_bound (hb : Orthonormal ℂ b) (hχ : ∀ i ∈ s, ‖χ i‖ ≤ 1)
    (ν t : ℝ) (x : X) : ‖wave s b deg χ ν t x‖ ≤ ‖x‖ := by
  apply project_bound s b (fun i => weight (deg i) ν t * χ i) hb _ x
  intro i hi
  rw [norm_mul,weight_unit,one_mul]
  exact hχ i hi

theorem wave_deriv (ν t : ℝ) (x r : X)
    (hr : ∀ i ∈ s, inner ℂ (b i) r = ((freq (deg i):ℂ) - (ν:ℂ)) * inner ℂ (b i) x) :
    HasDerivAt (fun u => wave s b deg χ ν u x) (Complex.I • wave s b deg χ ν t r) t := by
  unfold wave
  rw [Finset.smul_sum]
  apply HasDerivAt.fun_sum
  intro i hi
  have h := (((weight_deriv (deg i) ν t).mul_const (χ i)).mul_const
    (inner ℂ (b i) x)).smul_const (b i)
  rw [hr i hi,smul_smul]
  convert h using 1
  congr 1
  ring

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- B is the spatial cutoff of the backward flow tube. Only the operator
on the complement of the tube requires propagation estimates. -/
theorem local_duhamel (hb : Orthonormal ℂ b) (hχ : ∀ i ∈ s, ‖χ i‖ ≤ 1)
    (ν : ℝ) (x r : X) (A : X →L[ℂ] Y) (B : X →L[ℂ] X)
    (hr : ∀ i ∈ s, inner ℂ (b i) r = ((freq (deg i):ℂ) - (ν:ℂ)) * inner ℂ (b i) x)
    {ε : ℝ} (hprop : ∀ t ∈ Icc 0 Real.pi, ∀ y : X,
      ‖A (wave s b deg χ ν t (y-B y))‖ ≤ ε*‖y‖) :
    ‖A (wave s b deg χ ν Real.pi x) - A (wave s b deg χ ν 0 x)‖ ≤
      (‖A‖*‖B r‖ + ε*‖r‖)*Real.pi := by
  have hd (t : ℝ) : HasDerivAt (fun u => A (wave s b deg χ ν u x))
      (A (Complex.I • wave s b deg χ ν t r)) t :=
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (wave_deriv s b deg χ ν t x r hr)
  have hl (t : ℝ) (ht : t ∈ Ico 0 Real.pi) :
      ‖A (Complex.I • wave s b deg χ ν t r)‖ ≤ ‖A‖*‖B r‖ + ε*‖r‖ := by
    rw [map_smul,norm_smul,Complex.norm_I,one_mul]
    have hh := hprop t (Ico_subset_Icc_self ht) r
    rw [wave_sub,map_sub,norm_sub_rev] at hh
    refine (norm_le_norm_add_norm_sub (A (wave s b deg χ ν t (B r))) _).trans
      (add_le_add ?_ hh)
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (wave_bound s b deg χ hb hχ ν t (B r)) (norm_nonneg _))
  simpa only [sub_zero] using! norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hd t).hasDerivWithinAt) hl Real.pi (right_mem_Icc.mpr Real.pi_pos.le)

#print axioms local_duhamel
#print axioms weight_unit
#print axioms weight_deriv
#print axioms wave_sub
#print axioms project_bound
#print axioms wave_bound
#print axioms wave_deriv
end Helmholtz.Instability.P1Sphere
