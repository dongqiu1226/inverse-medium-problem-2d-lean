import Helmholtz.P1S6OrderedHS
import Helmholtz.BornCancellation

/-! Section 6.2. Identify the actual disk paths in the angular kernel
with the Born expansion, including the k² readout and no conjugation.
No propagation input is required for this identity. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model
open Helmholtz.Instability.Visits

def testing (t : ℝ) (z : ℂ) (v : Waves area) : Waves area →L[ℂ] ℂ :=
  (t^2)⁻¹ • (z • innerSL ℂ (star v))

theorem testing_apply (t : ℝ) (z : ℂ) (v u : Waves area) :
    testing t z v u = (t^2)⁻¹ • (z * bilinear v u) := by
  have he : bilinear v u = inner ℂ (star v) u := by
    rw [bilinear,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star v] with y hy
    rw [hy,RCLike.inner_apply]
    simp [mul_comm]
  rw [he]
  rfl

def multipliers (N : ℝ) (P : ℕ → Model ℂ) (j : ℕ) :=
  (waveOp area coordinates (P j) N).restrictScalars ℝ

theorem term_at (M : Model ℂ) (F : LocalOp) (N : ℝ) (P : ℕ → Model ℂ)
    (B : Waves area →L[ℝ] ℂ) (u : Waves area) (i : ℕ) (L : List ℕ) :
    Patch.term ((R M F).restrictScalars ℝ) (multipliers N P) B u (i::L) =
      B (pathAt M F N u ((i::L).map P)) := by
  induction L generalizing i u with
  | nil =>
    rw [Patch.term_cons,List.map_cons,List.map_nil]
    simp only [Patch.remaining,pathAt,lastSource,emit]
    rfl
  | cons j L ih =>
    have h := ih (R M F (waveOp area coordinates (P i) N u)) j
    rw [Patch.term_cons] at h
    rw [Patch.term_cons,Patch.remaining,List.map_cons,List.map_cons]
    unfold pathAt
    rw [lastSource]
    exact h

variable (M : Model ℂ) (A : Op ℂ LocalOp) (F : LocalOp) (t N : ℝ)
    (p : Slice ℂ) (P : ℕ → Model ℂ) (z : ℂ)

theorem path_weight (θ₁ θ₂ : Angle) (i : ℕ) (L : List ℕ) :
    pathWeight M A F t N θ₁ θ₂ p P z (i::L) =
      Patch.term ((R M F).restrictScalars ℝ) (multipliers N P)
        ((testing t z (total M F t θ₂)).restrictScalars ℝ)
        (projected M A p F t θ₁) (i::L) := by
  rw [term_at]
  exact (testing_apply _ _ _ _).symm

theorem full_kernel (r n : ℕ) (θ₂ θ₁ : Angle) :
    pathKernel M A F t N p P z (allVisits (2^r) (n+1)).toFinset θ₂ θ₁ =
      testing t z (total M F t θ₂) (patchSum (2^r) (multipliers N P)
        (((((R M F).restrictScalars ℝ).comp (patchSum (2^r) (multipliers N P)))^n)
          (projected M A p F t θ₁))) := by
  let B := (testing t z (total M F t θ₂)).restrictScalars ℝ
  let Q := patchSum (2^r) (multipliers N P)
  let G := (R M F).restrictScalars ℝ
  change ∑ L ∈ (allVisits (2^r) (n+1)).toFinset, pathWeight M A F t N θ₁ θ₂ p P z L =
    B (Q (((G.comp Q)^n) (projected M A p F t θ₁)))
  unfold Q
  rw [Patch.full_sum,List.sum_toFinset _ (nodup_allVisits _ _)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro L hL
  obtain ⟨hl,_⟩ := (mem_allVisits _ _ _).mp hL
  cases L with
  | nil => simp at hl
  | cons i L => exact path_weight _ _ _ _ _ _ _ _ _ _ _ _

#print axioms testing_apply
#print axioms term_at
#print axioms path_weight
#print axioms full_kernel
end Helmholtz.Instability.P1HS.Cone.WFC1
