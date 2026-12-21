import Helmholtz.P1S6CutParts

/-! Lemma 6.3, lines 2513–2555. Class C. Transfer of the ordinary Weyl estimates to kernels with a proper support cutoff. This step is independent of scale and of the transport construction. -/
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
theorem cut_defect_small {D : CompOp E F} {r : ℕ} (h₀ : ZeroEstimate A) (hk : Rapid K)
    (hp : BilinearSequence w v r (defect e A P r))
    (ht : ∀ i, 0 < t i) (hu : Tendsto t atTop (𝓝 0))
    (ha : SymbolSequence w a) (hd : SymbolSequence v d)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x) (hc : ∀ x, w x*v x=1)
    (hq : Small t r (fun i => P (t i) (a i) (d i) - D (t i) (a i) (d i))) :
    Small t r (fun i => defect e (cutOp K A) D r (t i) (a i) (d i)) := by
  have hp' : Small t r (fun i => defect e A P r (t i) (a i) (d i)) := hp t ht hu a d ha hd
  have h₁ := cut_series_small e h₀ hk ht hu ha hd hw hv hc r
  have h₂ := (hp'.sub hq).add h₁
  convert h₂ using 1
  funext i
  unfold defect
  abel

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem positive_two (x : E × E) : 0 < orderTwo x := by
  unfold orderTwo
  positivity

omit [FiniteDimensional ℝ E] in
theorem cut_left (h₀ : ZeroEstimate A) (hk : Rapid K)
    (hp : LeftEstimate e A P) : LeftEstimate e (cutOp K A) (cutLeft K P) := by
  have hw : ∀ x : E × E, 0 ≤ orderTwo x := fun x => (positive_two x).le
  have hv : ∀ x : E × E, 0 ≤ orderMinusTwo x := fun x => (decay_weight.range x).1
  have hc : ∀ x : E × E, orderTwo x * orderMinusTwo x = 1 :=
    fun x => mul_inv_cancel₀ (positive_two x).ne'
  have h := product_bounded h₀ (hp 1 (by decide)) hw hv hc
  intro r hr t ht hu a d ha hd
  exact cut_defect_small h₀ hk (hp r hr) ht hu ha hd hw hv hc
    (cut_left_small h hk decay_weight ht hu ha hd r)

omit [FiniteDimensional ℝ E] in
theorem cut_right (h₀ : ZeroEstimate A) (hk : Rapid K)
    (hp : RightEstimate e A P) : RightEstimate e (cutOp K A) (cutRight K P) := by
  have hw : ∀ x : E × E, 0 ≤ orderMinusTwo x := fun x => (decay_weight.range x).1
  have hv : ∀ x : E × E, 0 ≤ orderTwo x := fun x => (positive_two x).le
  have hc : ∀ x : E × E, orderMinusTwo x * orderTwo x = 1 :=
    fun x => inv_mul_cancel₀ (positive_two x).ne'
  have h := product_bounded h₀ (hp 1 (by decide)) hw hv hc
  intro r hr t ht hu a d ha hd
  exact cut_defect_small h₀ hk (hp r hr) ht hu ha hd hw hv hc
    (cut_right_small h hk decay_weight ht hu ha hd r)

#print axioms cut_defect_small
#print axioms positive_two
#print axioms cut_left
#print axioms cut_right
end Model
end Helmholtz.Instability.P1Flow

