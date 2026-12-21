import Helmholtz.P1S6CutBasic

/-! Lemma 6.3, lines 2513–2555. Class C. All three errors caused by a cutoff. The product is masked on the lower-order factor only. The Weyl series is masked after multiplying the coefficients. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open Complex

open Cutoff Filter
open scoped Topology
variable {K : Mask E} {e : Fin 2 → E} {A : Op E F} {P : CompOp E F}
    {w v : E × E → ℝ} {a d : ℕ → Slice E} {t : ℕ → ℝ}

omit [FiniteDimensional ℝ E] in
theorem cut_series_small (e : Fin 2 → E) (h₀ : ZeroEstimate A) (hk : Rapid K)
    (ht : ∀ i, 0 < t i) (hu : Tendsto t atTop (𝓝 0))
    (ha : SymbolSequence w a) (hd : SymbolSequence v d)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x) (hc : ∀ x, w x*v x=1) (r : ℕ) :
    Small t r (fun i => A (t i) (expand e r (t i) (a i) (d i)) -
      cutOp K A (t i) (expand e r (t i) (a i) (d i))) := by
  simp only [expanded_op,← Finset.sum_sub_distrib,← smul_sub]
  exact Small.sum (Finset.range r) (fun j i => ((t i:ℂ)*scale)^j •
    (realOp A (t i) (sliceWeyl e j (a i) (d i)) -
     realOp (cutOp K A) (t i) (sliceWeyl e j (a i) (d i))))
    (fun j => (cut_real_small h₀ hk ht hu (weyl_bounded e ha hd hw hv hc j) r).shift ht hu _ _)

omit [FiniteDimensional ℝ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem cut_left_small (hp : BilinearSequence w v 0 (fun h a d => P h a d))
    (hk : Rapid K) (hv : Good v) (ht : ∀ i, 0 < t i) (hu : Tendsto t atTop (𝓝 0))
    (ha : SymbolSequence w a) (hd : SymbolSequence v d) (r : ℕ) :
    Small t r (fun i => P (t i) (a i) (d i) - cutLeft K P (t i) (a i) (d i)) := by
  apply small_unscale ht
  obtain ⟨C,hC⟩ := hp t ht hu a _ ha (hk v hv t ht hu d hd r)
  simp only [map_smul,map_sub,pow_zero,mul_one] at hC
  exact ⟨C,hC⟩

omit [FiniteDimensional ℝ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem cut_right_small (hp : BilinearSequence w v 0 (fun h a d => P h a d))
    (hk : Rapid K) (hw : Good w) (ht : ∀ i, 0 < t i) (hu : Tendsto t atTop (𝓝 0))
    (ha : SymbolSequence w a) (hd : SymbolSequence v d) (r : ℕ) :
    Small t r (fun i => P (t i) (a i) (d i) - cutRight K P (t i) (a i) (d i)) := by
  apply small_unscale ht
  obtain ⟨C,hC⟩ := hp t ht hu _ d (hk w hw t ht hu a ha r) hd
  simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,pow_zero,mul_one] at hC
  exact ⟨C,hC⟩

#print axioms cut_series_small
#print axioms cut_left_small
#print axioms cut_right_small
end Model
end Helmholtz.Instability.P1Flow

