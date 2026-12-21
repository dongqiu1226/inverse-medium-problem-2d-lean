import Helmholtz.P1S6Generator
import Helmholtz.P1Born

/-! Section 6, lines 2489–2510, 2586–2604, C.
A smooth scattering kernel and conservation of flux on dense incident data
give the actual HS logarithmic derivative and relative path required by
the Taylor estimate. No differentiability of the logarithmic derivative or
unitary extension is an input. -/

noncomputable section
open ContinuousLinearMap MeasureTheory Filter Set
open scoped Topology InnerProduct
namespace Helmholtz.Instability.P1HS

variable {ι X D : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] (b : HilbertBasis ι ℂ X)

theorem contraction {S : X →L[ℂ] X} (h : star S * S = 1) :
    ‖S‖ ≤ 1 ∧ ‖star S‖ ≤ 1 := by
  have h₁ : ‖S‖ ≤ 1 := by
    apply S.opNorm_le_bound zero_le_one
    intro x
    rw [one_mul]
    exact ((norm_map_iff_adjoint_comp_self S).mpr h x).le
  exact ⟨h₁, by simpa only [star_eq_adjoint, LinearIsometryEquiv.norm_map]⟩

variable [Nontrivial X]

theorem logarithmic_path {S : ℝ → X →L[ℂ] X} {V : ℝ → Columns ι X}
    {g : D → X} (dense : DenseRange g)
    {n : ℕ} {a k α : ℝ} (ha : 0 < a) (hk : 0 < k) (hα : 0 ≤ α)
    {U : Set ℝ} (hu : IsOpen U) (hsub : Icc (-a) a ⊆ U)
    (hv : ∀ m : ℕ, ContDiffOn ℝ m V U)
    (hlift : ∀ t ∈ U, includeHS b (V t) = S t - 1)
    (hflux : ∀ t ∈ U, ∀ i j, inner ℂ (S t (g i)) (S t (g j)) = inner ℂ (g i) (g j)) :
    ∃ B : ℝ → Columns ι X,
      (∀ t ∈ U, includeHS b (B t) = star (S t) * deriv S t) ∧
      (∀ j : ℕ, ∀ t ∈ U, includeHS b (iteratedDeriv j B t) =
        iteratedDeriv j ((fun t => star (S t)) * deriv S) t) ∧
      Evolution B n a k α (α * k^(-(1/2:ℝ)) * ‖V a - V (-a)‖) := by
  obtain ⟨left,hl,_⟩ := left_action (Y := X) (Z := X) b
  obtain ⟨right,hr⟩ := right_action b
  let B := fun t => left (star (S t)) (deriv V t)
  have he (t : ℝ) (ht : t ∈ U) : S t = 1 + includeHS b (V t) := by
    rw [hlift t ht, add_comm, sub_add_cancel]
  have hs (j : ℕ) : ContDiffOn ℝ j S U := by
    exact (contDiffOn_const.add ((includeHS b).contDiff.comp_contDiffOn (hv j))).congr he
  have hv' (t : ℝ) (ht : t ∈ U) : DifferentiableAt ℝ V t :=
    ((hv 1).contDiffAt (hu.mem_nhds ht)).differentiableAt (by simp)
  have hB (t : ℝ) (ht : t ∈ U) : includeHS b (B t) = star (S t) * deriv S t := by
    have hD : deriv S t = includeHS b (deriv V t) := by
      have hh := (includeHS b).hasFDerivAt.comp_hasDerivAt t (hv' t ht).hasDerivAt
      exact ((hh.const_add (1 : X →L[ℂ] X)).congr_of_eventuallyEq
        (by filter_upwards [hu.mem_nhds ht] with s h using he s h)).deriv
    rw [hD]
    exact hl _ _
  have hcont (j : ℕ) (t : ℝ) (ht : t ∈ U) : ContDiffAt ℝ j B t := by
    have hvj : ContDiffAt ℝ j (deriv V) t :=
      ((hv (j+1)).contDiffAt (hu.mem_nhds ht)).derivWithin (by simp)
    let C := (starL' ℝ : (X →L[ℂ] X) ≃L[ℝ] (X →L[ℂ] X)).toContinuousLinearMap
    have hsj : ContDiffAt ℝ j (fun u => star (S u)) t :=
      C.contDiff.contDiffAt.comp t ((hs j).contDiffAt (hu.mem_nhds ht))
    exact (left.contDiff.contDiffAt.comp t hsj).clm_apply hvj
  have hunit (t : ℝ) (ht : t ∈ U) := green_unitary b dense (hlift t ht) (hflux t ht)
  refine ⟨B,hB,?_,?_⟩
  · intro j t ht
    have h : (fun s => includeHS b (B s)) =ᶠ[𝓝 t] (fun s => star (S s)) * deriv S :=
      by filter_upwards [hu.mem_nhds ht] with s h using hB s h
    exact (differentiate (includeHS b) (hcont j t ht)).symm.trans (h.iteratedDeriv_eq j)
  · refine evolution_of_scattering_lift (S := S) (V := V) (ideal b) right hr ha hα hk
      (fun j _ t ht => hcont j t (hsub ht)) ?_ ?_ rfl
    · intro t ht
      refine ⟨hv' t (hsub ht),?_⟩
      filter_upwards [hu.mem_nhds (hsub ht)] with u h
      exact ⟨hlift u h, (hunit u h).2, (hunit u h).1⟩
    · intro t ht
      exact ⟨hB t (hsub ht), contraction (hunit t (hsub ht)).1⟩

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (c : HilbertBasis ι ℂ (Waves μ)) [Countable ι]

theorem measured {F G : Kernel Ω} (α : ℂ) :
    Real.sqrt (∫ x, ∫ y, ‖α * (F x y - G x y)‖^2 ∂μ ∂μ) =
      ‖α‖ * ‖kernelMap μ c F - kernelMap μ c G‖ := by
  rw [← map_sub]
  simp_rw [norm_mul, mul_pow, integral_const_mul]
  have h : (∫ x, ∫ y, ‖F x y - G x y‖^2 ∂μ ∂μ) = ‖kernelMap μ c (F-G)‖^2 :=
    (kernel_energy μ c (F-G)).symm
  rw [h, ← mul_pow, Real.sqrt_sq (by positivity)]

#print axioms contraction
#print axioms logarithmic_path
#print axioms measured
end Helmholtz.Instability.P1HS

