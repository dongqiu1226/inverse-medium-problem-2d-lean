import InxOddPair
import InxKernelHS

/-!
TeX 2281–2284, 2304–2310 and 2481–2482. Restore the exact far-field
and scattering normalizations and the reflected observation angle.
The final Hilbert–Schmidt norm is taken on the unit circle with dθ.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology

namespace Helmholtz.Instability.PatchChain
open Helmholtz.Instability.OffAxis Helmholtz.AngularHS
open Helmholtz.Optimality.AngularParity Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Simple.CircularData

def alpha (k : ℝ) := (Real.sqrt (2*π/k):ℂ) * turn (-(π/4))

def farWeight (k : ℝ) (d : ℕ) :=
  turn (π/4) * (k:ℂ) * (Real.sqrt k:ℂ) * (d.factorial:ℂ) / (Real.sqrt (8*π):ℂ)

def scatterWeight (k : ℝ) (d : ℕ) :=
  Complex.I * (k:ℂ)^2 * (d.factorial:ℂ) / ((4*π:ℝ):ℂ)

theorem alpha_nonzero {k : ℝ} (hk : 0 < k) : alpha k ≠ 0 := by
  apply mul_ne_zero
  · exact Complex.ofReal_ne_zero.mpr (by positivity)
  · exact Complex.exp_ne_zero _

theorem exact_weight {k : ℝ} (hk : 0 < k) (d : ℕ) :
    (alpha k)⁻¹ * farWeight k d = scatterWeight k d := by
  have hi : turn (-(π/4)) * Complex.I = turn (π/4) := by
    have hh : turn (π/2)=Complex.I := by simp [turn_formula]
    rw [← hh,← turn_add,show -(π/4)+π/2=π/4 by ring]
  have hr : Real.sqrt (2*π/k)*Real.sqrt (8*π)*Real.sqrt k=4*π := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity),
      show 2*π/k*(8*π)*k=(4*π)^2 by field_simp; ring,
      Real.sqrt_sq (by positivity)]
  have he : (Real.sqrt (2*π/k):ℂ)*(Real.sqrt (8*π):ℂ)*(Real.sqrt k:ℂ)=((4*π:ℝ):ℂ) := by
    exact_mod_cast hr
  have hsq : (Real.sqrt k:ℂ)^2=(k:ℂ) := by exact_mod_cast Real.sq_sqrt hk.le
  rw [inv_mul_eq_iff_eq_mul₀ (alpha_nonzero hk),farWeight,alpha,scatterWeight]
  have hs : (Real.sqrt (8*π):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hπ : ((4*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← mul_div_assoc,div_eq_div_iff hs hπ,← he,← hi]
  linear_combination turn (-(π/4))*Complex.I*(k:ℂ)*(d.factorial:ℂ)*
    (Real.sqrt (2*π/k):ℂ)*(Real.sqrt (8*π):ℂ) * hsq

theorem scatter_size {k : ℝ} (hk : 0 < k) (d : ℕ) :
    ‖scatterWeight k d‖ = ((d.factorial:ℝ)/(4*π))*k^(2:ℝ) := by
  rw [scatterWeight,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_I,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hk.le,
    Real.norm_of_nonneg (by positivity),Real.rpow_two]
  have he : ‖(d.factorial:ℂ)‖=(d.factorial:ℝ) := by simp
  rw [he]
  ring

abbrev Pair := ℝ × ℝ
abbrev AngularOp := CircleSpace 1 →L[ℂ] CircleSpace 1

def bornKernel (d : ℕ) (f : Values Pair) : Values Pair :=
  fun N k z ↦ (alpha k)⁻¹ * farWeight k d * f N k (z.1-π,z.2)

theorem flat_kernel {d J : ℕ} {f : Values Pair} (hf : Flat J f) :
    Flat J (bornKernel d f) := by
  let g : Values Pair := fun N k z ↦ f N k (z.1-π,z.2)
  have hg : Flat J g := by
    intro A hA
    obtain ⟨C,M,hC,hM⟩ := hf A hA
    exact ⟨C,M,hC,fun N hn hN k hk z ↦ hM N hn hN k hk _⟩
  refine hg.loss (b := (d.factorial:ℝ)/(4*π)) (p := 2) (by positivity) (by norm_num) ?_
  intro N hN k hk z
  have hp := (band_data hN hk).2.2
  rw [bornKernel,norm_mul,exact_weight hp,scatter_size hp]


theorem unit_area : ((radiusArc 1).prod (radiusArc 1)).real univ = (2*π)*(2*π) := by
  letI := finite_radius 1
  have h := Measure.prod_prod (μ := radiusArc 1) (ν := radiusArc 1) univ univ
  rw [Set.univ_prod_univ] at h
  rw [Measure.real_def,h]
  simp only [radiusArc,ENNReal.ofReal_one,one_smul,arc_mass,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*π)]

theorem circle_hs {T : AngularOp} {K : ℝ → ℝ → ℂ}
    (hc : Continuous (Function.uncurry K)) (ht : IsBoundaryKernel T K)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ β α, ‖K β α‖ ≤ b) :
    FiniteHS T ∧ hsNorm T ≤ 2*π*b := by
  letI := finite_radius 1
  obtain ⟨h₀,h₁⟩ := kernel_hs zero_lt_one hc ht
  have hi : Integrable (fun z : ℝ × ℝ ↦ ‖K z.1 z.2‖^2)
      ((radiusArc 1).prod (radiusArc 1)) := by
    rw [boundary_pair zero_le_one]
    exact (angular_mem (hc.norm.pow 2)).smul_measure ENNReal.ofReal_ne_top
  have he : boundaryEnergy 1 K ≤ (2*π*b)^2 := by
    calc
      _ ≤ ∫ _ : ℝ × ℝ, b^2 ∂((radiusArc 1).prod (radiusArc 1)) :=
        integral_mono hi (integrable_const _) (fun _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (h _ _) _)
      _ = _ := by
        rw [integral_const,smul_eq_mul,unit_area]
        ring
  exact ⟨h₀,h₁.trans ((Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq (by positivity)))⟩

/-- One bound and threshold for the finite set of all odd degrees.
S is the actual angular derivative operator. The kernel realization
is recorded separately from the source pairing f. -/
theorem odd_hs {r J : ℕ} {f : ℕ → Values Pair}
    (hf : ∀ d : ℕ, d < 2*r → d%2=1 → Flat J (f d))
    (S : ℕ → ℝ → ℕ → AngularOp)
    (ht : ∀ N : ℕ, 1 ≤ N → ∀ k : ℝ, Band J N k → ∀ d : ℕ, d < 2*r → d%2=1 →
      let K := bornKernel d (f d) N k
      Continuous K ∧ IsBoundaryKernel (S N k d) (fun β α ↦ K (β,α)))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧ ∀ N : ℕ, M ≤ N → 1 ≤ N →
      ∀ k : ℝ, Band J N k → ∀ d : ℕ, d < 2*r → d%2=1 →
        FiniteHS (S N k d) ∧ hsNorm (S N k d) ≤ C*(N:ℝ)^(-A) := by
  obtain ⟨C,M,hC,hM⟩ := uniform_odd (r := r) (f := fun d ↦ bornKernel d (f d))
    (fun d hd ho ↦ flat_kernel (hf d hd ho)) hA
  refine ⟨2*π*C,M,by positivity,?_⟩
  intro N hn hN k hk d hd ho
  obtain ⟨hc,he⟩ := ht N hN k hk d hd ho
  rw [mul_assoc]
  exact circle_hs (K := fun β α => bornKernel d (f d) N k (β,α)) hc he (by positivity) (fun β α ↦ hM N hn hN k hk d hd ho (β,α))

#print axioms alpha_nonzero
#print axioms exact_weight
#print axioms scatter_size
#print axioms flat_kernel
#print axioms unit_area
#print axioms circle_hs
#print axioms odd_hs

end Helmholtz.Instability.PatchChain
end
