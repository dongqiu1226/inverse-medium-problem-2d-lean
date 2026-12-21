import Mathlib

/-!
Lemma 3.1 (time Fourier series). Extend scalar interval Parseval to a
separable complex Hilbert space by summing squared matrix coefficients.
No regularity of the periodic extension at the endpoints is needed.
-/
noncomputable section
open Set MeasureTheory
open scoped Real Topology
namespace Helmholtz.WFA2

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] {a b : ℝ} {f : ℝ → X}

theorem component_fourier (hab : a < b) (hf : Continuous f)
    (L : X →L[ℂ] ℂ) (j : ℤ) :
    fourierCoeffOn hab (fun t ↦ L (f t)) j = L (fourierCoeffOn hab f j) := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  have hc : Continuous (fun t : ℝ ↦ fourier (-j) (t : AddCircle (b-a)) • f t) :=
    ((fourier (-j)).continuous.comp (by fun_prop :
      Continuous (fun t : ℝ ↦ (t : AddCircle (b-a))))).smul hf
  rw [L.map_smul_of_tower, ← L.intervalIntegral_comp_comm (hc.intervalIntegrable a b)]
  simp_rw [map_smul]

omit [CompleteSpace X] in
theorem basis_square (e : HilbertBasis ι ℂ X) (x : X) :
    HasSum (fun i ↦ ‖inner ℂ (e i) x‖^2) (‖x‖^2) := by
  have h : HasSum (fun i ↦ ‖e.repr x i‖^2) (‖e.repr x‖^2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (e.repr x)
  simpa only [HilbertBasis.repr_apply_apply, LinearIsometryEquiv.norm_map] using h

omit [CompleteSpace X] in
theorem integrated_basis [Countable ι] (e : HilbertBasis ι ℂ X) (hf : Continuous f)
    (a b : ℝ) :
    HasSum (fun i ↦ ∫ t in a..b, ‖inner ℂ (e i) (f t)‖^2)
      (∫ t in a..b, ‖f t‖^2) := by
  let F := fun i t ↦ ‖inner ℂ (e i) (f t)‖^2
  have hm (i : ι) : Continuous (F i) :=
    ((continuous_const.inner (𝕜 := ℂ) hf).norm.pow 2)
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (F := F) F
    (fun i ↦ (hm i).aestronglyMeasurable)
    (fun i ↦ ae_of_all _ fun t _ ↦ le_of_eq (Real.norm_of_nonneg (sq_nonneg _)))
    (ae_of_all _ fun t _ ↦ (basis_square e (f t)).summable) ?_
    (ae_of_all _ fun t _ ↦ basis_square e (f t))
  rw [show (fun t ↦ ∑' i, F i t) = (fun t ↦ ‖f t‖^2) from
    funext fun t ↦ (basis_square e (f t)).tsum_eq]
  exact (hf.norm.pow 2).intervalIntegrable _ _

theorem exchange_nonneg {J : Type*} {F : ι → J → ℝ} {A : ι → ℝ} {B : J → ℝ} {s : ℝ}
    (hn : ∀ i j, 0 ≤ F i j) (hr : ∀ i, HasSum (F i) (A i))
    (hc : ∀ j, HasSum (fun i ↦ F i j) (B j)) (ht : HasSum A s) : HasSum B s := by
  have hs : Summable (Function.uncurry F) := by
    refine (summable_prod_of_nonneg (fun z ↦ hn z.1 z.2)).mpr
      ⟨fun i ↦ (hr i).summable, ?_⟩
    exact ht.summable.congr (fun i ↦ (hr i).tsum_eq.symm)
  have hu := hs.hasSum.prod_fiberwise (g := A) hr
  have hv := hs.prod_symm.hasSum.prod_fiberwise (g := B) hc
  have hw : (∑' z : J × ι, F z.2 z.1) = s := by
    rw [← show (∑' z : ι × J, Function.uncurry F z) = s from hu.unique ht]
    exact (Equiv.prodComm J ι).tsum_eq (Function.uncurry F)
  exact hw ▸ (show HasSum B (∑' z : J × ι, F z.2 z.1) from hv)

theorem hilbert_parseval [Countable ι] (e : HilbertBasis ι ℂ X) (hab : a < b)
    (hf : Continuous f) :
    HasSum (fun j ↦ ‖fourierCoeffOn hab f j‖^2) ((b-a)⁻¹ * ∫ t in a..b, ‖f t‖^2) := by
  let L := fun i ↦ innerSL ℂ (e i)
  refine exchange_nonneg (F := fun i j ↦ ‖inner ℂ (e i) (fourierCoeffOn hab f j)‖^2)
    (fun _ _ ↦ sq_nonneg _) ?_ (fun j ↦ basis_square e _)
    ((integrated_basis e hf a b).mul_left (b-a)⁻¹)
  intro i
  have hc : Continuous (fun t ↦ L i (f t)) := (L i).continuous.comp hf
  have hm : MemLp (fun t ↦ L i (f t)) 2 (volume.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
        ((hc.norm.pow 2).intervalIntegrable _ _))
  have h := hasSum_sq_fourierCoeffOn hab hm
  simp_rw [component_fourier hab hf (L i), smul_eq_mul] at h
  exact h

#print axioms component_fourier
#print axioms basis_square
#print axioms integrated_basis
#print axioms exchange_nonneg
#print axioms hilbert_parseval
end Helmholtz.WFA2
end
