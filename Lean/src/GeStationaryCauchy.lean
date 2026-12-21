import GeStationaryQuadratic

/-!
Lemma 5.7, lines 1870–1876. Classification C.
Use the nonnegative real quadratic polynomial pointwise in the two
angular variables, then integrate and take the discriminant.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

theorem discriminant_bound {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a*t^2 + 2*b*t + c) : b^2 ≤ a*c := by
  rcases ha.eq_or_lt with h₀|h₀
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    have he := h (-(c+1)/(2*b))
    have he' : 2*b*(-(c+1)/(2*b)) = -(c+1) := by field_simp
    rw [he'] at he
    linarith
  have he := h (-b/a)
  have hv : a*((a*(-b/a)^2+2*b*(-b/a)+c)) = a*c-b^2 := by
    field_simp
    <;> ring
  apply sub_nonneg.mp
  rw [← hv]
  exact mul_nonneg ha he

theorem complex_positive (u v : ℂ) (t : ℝ) :
    0 ≤ (conj u*u).re*t^2 + 2*(conj u*v).re*t + (conj v*v).re := by
  have he : (conj u*u).re*t^2 + 2*(conj u*v).re*t + (conj v*v).re =
      (u.re*t+v.re)^2+(u.im*t+v.im)^2 := by
    simp [Complex.mul_re]
    <;> ring
  rw [he]
  positivity

variable {ι : Type} [Fintype ι] {χ : Cuts ι}
  {μ : Space} {ν : Edge} [SFinite μ] [IsFiniteMeasure ν]
  {k A B : ℝ} {U P : Probe} {g v : Scalar}

theorem angular_diag (μ : Space) (χ : Cuts ι) (P : Probe) (k : ℝ) (v : Scalar) (p : PairY) :
    angularForm μ χ P P k v v p = k*(overlap χ p*‖response μ P v p‖^2) := by
  unfold angularForm angularPair
  rw [mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem form_positive (hχ : ArcSquare χ) (hk : 0 ≤ k)
    (μ : Space) (U P : Probe) (g v : Scalar) (p : PairY) (t : ℝ) :
    0 ≤ angularForm μ χ U U k g g p*t^2 +
      2*angularForm μ χ U P k g v p*t + angularForm μ χ P P k v v p := by
  have he := mul_nonneg (mul_nonneg hk (hχ.overlap_bounds p).1)
    (complex_positive (response μ U g p) (response μ P v p) t)
  unfold angularForm angularPair
  convert he using 1 <;> first | rfl | ring

theorem quadratic_bound (hχ : ArcSquare χ) (hk : 0 ≤ k)
    (hU : BoundedProbe U A) (hP : BoundedProbe P B)
    (hg : Test μ g) (hv : Test μ v) :
    pairing μ (kernel ν U P χ k) g v ^ 2 ≤
      pairing μ (kernel ν U U χ k) g g * pairing μ (kernel ν P P χ k) v v := by
  obtain ⟨_,hi,he⟩ := quadratic_identity (ν := ν) hχ hU hU hg hg k
  obtain ⟨_,hj,hf⟩ := quadratic_identity (ν := ν) hχ hU hP hg hv k
  obtain ⟨_,hl,hr⟩ := quadratic_identity (ν := ν) hχ hP hP hv hv k
  rw [he,hf,hr]
  apply discriminant_bound
  · apply integral_nonneg
    intro p
    rw [angular_diag]
    exact mul_nonneg hk (mul_nonneg (hχ.overlap_bounds p).1 (sq_nonneg _))
  intro t
  have hsum : Integrable (fun p ↦ angularForm μ χ U U k g g p*t^2 + 2*angularForm μ χ U P k g v p*t) (ν.prod ν) :=
    (hi.mul_const (t^2)).add ((hj.const_mul 2).mul_const t)
  rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
    ← integral_add (hi.mul_const _) ((hj.const_mul _).mul_const _),
    ← integral_add hsum hl]
  exact integral_nonneg fun p ↦ form_positive hχ hk μ U P g v p t

#print axioms discriminant_bound
#print axioms complex_positive
#print axioms angular_diag
#print axioms form_positive
#print axioms quadratic_bound
end Helmholtz.Paper.Stationary
end
