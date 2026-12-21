import GeStationaryTests

/-!
Lemma 5.7, lines 1876 and 1903–1911. Classification C.
The unweighted data energy controls the weighted ray form up to the
integrated error. For the second probe the square root of the Riesz
energy controls the full quadratic factor.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {ι : Type} [Fintype ι] {χ : Cuts ι} {Ω : ι → Set ℝ}
  {F : Optics} {R A L k c C B : ℝ}

theorem weighted_upper (h : F.Regular R A) (hχ : ArcCover χ Ω L A)
    (hk : 1 ≤ k) (v : Input)
    (he : finiteForm R (deviation F R L k χ false false) v v)
    (hb : |pairing (interior R) (deviation F R L k χ false false) v v| ≤ B) :
    finiteForm R (model F false false) v v ∧
    pairing (interior R) (model F false false) v v ≤ observed F R L k v ^ 2 + B := by
  letI := observation_edge_finite L
  letI := observation_disk_finite R
  have hv := square_test R v
  have hp := h.field_bound hk false
  have hi := (quadratic_identity (ν := edgeMeasure L) hχ.1 hp hp hv hv k).1
  obtain ⟨hm,ht⟩ := compare_model hi he
  refine ⟨hm,?_⟩
  rw [ht,sub_eq_add_neg]
  exact add_le_add (diagonal_control (ν := edgeMeasure L)
    hχ.1 (zero_le_one.trans hk) hp hv).2 ((neg_le_abs _).trans hb)

theorem mixed_upper (hR : 1 < R) (h : F.Regular R A)
    (hw : PeriodicOptics F R L) (hχ : ArcCover χ Ω L A)
    (hg : Geometry F R c) (hk : 1 ≤ k) (hC : 0 ≤ C)
    (hf : FinitePhase F Ω R L k (ampCost A) C)
    (v : Input) {g : Scalar} (ht : Continuous g) (hs : HasCompactSupport g) :
    finiteForm R (physicalKernel F R L k χ true false) g v ∧
      |pairing (interior R) (physicalKernel F R L k χ true false) g v| ≤
        observed F R L k v * Real.sqrt (rieszBudget (Fintype.card ι) L A c C*riesz R g) := by
  letI := observation_edge_finite L
  letI := observation_disk_finite R
  have hv := square_test R v
  have hq := compact_test R ht hs
  have hp := h.field_bound hk false
  have hu := h.field_bound hk true
  have hr := kernel_riesz h hw hχ hg hk hC hf true true
  have hn : 0 ≤ rieszBudget (Fintype.card ι) L A c C :=
    add_nonneg (mul_nonneg (error_pos _ _ _ hg.1 hC).le (by norm_num))
      (leadingBudget_pos hg.1).le
  have ha := (stationary_riesz hR hn (kernel_measurable h hk hχ true true) hr ht hs).2
  exact ⟨(quadratic_identity (ν := edgeMeasure L) hχ.1 hu hp hq hv k).1,
    (positive (ν := edgeMeasure L) hχ.1 (zero_le_one.trans hk) hu hp hq hv).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((le_abs_self _).trans ha))
        (observed_nonneg _ _ _ _ _))⟩

#print axioms weighted_upper
#print axioms mixed_upper
end Helmholtz.Paper.Stationary
end
