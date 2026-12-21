import ScCommonAnnulus

/-!
Paper 4.8, lines 1241–1245. Error transmission from
the two single-kernel Fourier insertions. Only a global
L² error on each row is needed.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def rowSize (u : Plane → ℂ) (A : ℝ) : Prop :=
  boundedRow u ∧ (∫ x, ‖u x‖^2) ≤ A^2

def rowCap (v : Plane → ℂ) (B : ℝ) : Prop :=
  AEStronglyMeasurable v volume ∧ ∀ x, ‖v x‖ ≤ B

variable {r R h A B C D : ℝ} {f : Signal} {u v p q : Plane → ℂ}
variable {φ : Plane → ℝ} {P : ℝ → Op}

theorem piece_row (hu : rowSize u A) (ha : 0 ≤ A) (hv : rowCap v B) (f : Signal) :
    Integrable (fun y : Plane ↦ u y*v y*f y) ∧
      ‖∫ y : Plane, u y*v y*f y‖ ≤ A*B*‖f‖ := by
  have hf : boundedRow (fun y ↦ f y) :=
    ⟨(Lp.memLp f).aestronglyMeasurable,(Lp.memLp f).norm.integrable_sq⟩
  obtain ⟨hi,hb⟩ := row_cauchy hu.1 hf ha (norm_nonneg f) hu.2 (signal_energy f).ge
  have hm := hu.1.1.mul hv.1 |>.mul hf.1
  have ht (y : Plane) : ‖u y*v y*f y‖ ≤ ‖u y‖*‖f y‖*B := by
    rw [norm_mul,norm_mul,mul_right_comm]
    exact mul_le_mul_of_nonneg_left (hv.2 y) (by positivity)
  have h₁ := hi.mul_const B
  have h₂ := h₁.mono' hm (Eventually.of_forall ht)
  refine ⟨h₂,(norm_integral_le_integral_norm _).trans
    ((integral_mono h₂.norm h₁ ht).trans ?_)⟩
  rw [integral_mul_const,mul_right_comm A]
  exact mul_le_mul_of_nonneg_right hb ((norm_nonneg _).trans (hv.2 0))

theorem row_leak (f : Signal)
    (hp : rowSize (fun y ↦ u y - incomingRow p y) A)
    (hq : rowSize (fun y ↦ v y - incomingRow q y) C)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hv : rowCap v B) (hl : rowCap (incomingRow p) D)
    (hz : Integrable (fun y : Plane ↦ incomingRow p y * incomingRow q y * f y))
    (he : (∫ y : Plane, incomingRow p y * incomingRow q y * f y) = 0) :
    Integrable (fun y : Plane ↦ u y * v y * f y) ∧
      ‖∫ y : Plane, u y*v y*f y‖ ≤ (A*B+C*D)*‖f‖ := by
  obtain ⟨h₁,h₁'⟩ := piece_row hp ha hv f
  obtain ⟨h₂,h₂'⟩ := piece_row hq hc hl f
  have h : (fun y : Plane ↦ u y*v y*f y) = fun y ↦
      (u y - incomingRow p y)*v y*f y + (v y - incomingRow q y)*incomingRow p y*f y +
      incomingRow p y*incomingRow q y*f y := by
    funext y
    ring
  erw [h,integral_add (h₁.add h₂) hz,integral_add h₁ h₂,he,add_zero,add_mul]
  exact ⟨(h₁.add h₂).add hz,(norm_add_le _ _).trans (add_le_add h₁' h₂')⟩

theorem complement_norm (hn : ‖P h‖ ≤ 1) (f : Signal) : ‖f - P h f‖ ≤ 2*‖f‖ := by
  have hx := ((P h).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hx)


theorem retained_leak (inv : SmoothInversion) (hi : InverseL1 physicalFrame)
    (hh : 0 < h) (hr : 0 < r) (hφ : SumAnnulus r R φ)
    (hP : Acts physicalFrame P (complexSymbol φ)) (hn : ‖P h‖ ≤ 1)
    (hp : Integrable p) (hq : Integrable q) (hs : sumSupported h r R p q)
    (hm : MemLp (incomingRow p) 2 volume)
    (h₁ : rowSize (fun y ↦ u y - incomingRow p y) A)
    (h₂ : rowSize (fun y ↦ v y - incomingRow q y) C)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hv : rowCap v B) (hl : rowCap (incomingRow p) D)
    (f : Signal) :
    ‖∫ y : Plane, u y*v y*(f - P h f : Signal) y‖ ≤ 2*(A*B+C*D)*‖f‖ := by
  obtain ⟨hz,he⟩ := annulus_annihilate inv hi hh hr hφ hP hp hq hs hm f
  have hb := (norm_nonneg _).trans (hv.2 0)
  have hd := (norm_nonneg _).trans (hl.2 0)
  exact (row_leak _ h₁ h₂ ha hc hv hl hz he).2.trans
    ((mul_le_mul_of_nonneg_left (complement_norm hn f) (by positivity)).trans_eq (by ring))

#print axioms piece_row
#print axioms row_leak
#print axioms complement_norm
#print axioms retained_leak

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
