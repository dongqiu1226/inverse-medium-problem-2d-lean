import CnWeakPoisson

/-!
Lemma 3.1, lines 619–620. Construct bounded linear coordinate maps for
every weak derivative. The input is the free graph itself. Uniqueness is
needed only on the interior disk. The selected representatives are
genuinely zero-extended L² derivatives.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.WaveWindow.FirstWave.PlanarTests (mult mult_ae mult_bound multField)


variable {r R M : ℝ} {u : Space}

def Selected (r : ℝ) (u : Space) (D : FirstJet) (Q : SecondJet) (M : ℝ) : Prop :=
  (∀ i, WeakPartial r i u (D i)) ∧
  (∀ i j, WeakPartial r j (D i) (Q i j)) ∧
  (∀ i, trim r (D i) = D i) ∧
  (∀ i j, trim r (Q i j) = Q i j) ∧
  jetNorm r u D Q ≤ M

theorem WeakTwo.zero_extension (h : WeakTwo r u M) :
    ∃ D : FirstJet, ∃ Q : SecondJet, Selected r u D Q M := by
  obtain ⟨_,D,Q,hD,hQ,he⟩ := h
  refine ⟨fun i ↦ trim r (D i),fun i j ↦ trim r (Q i j),
    fun i ↦ (hD i).trimmed,fun i j ↦ ((hQ i j).change (trim_same _ _)).trimmed,
    fun i ↦ trim_id _ _,fun i j ↦ trim_id _ _,?_⟩
  unfold jetNorm at he ⊢
  linarith only [he,trim_norm r (D 0),trim_norm r (D 1),trim_norm r (Q 0 0),
    trim_norm r (Q 0 1),trim_norm r (Q 1 0),trim_norm r (Q 1 1)]

theorem Selected.coordinate {D : FirstJet} {Q : SecondJet} (h : Selected r u D Q M) :
    (∀ i, ‖D i‖ ≤ M) ∧ (∀ i j, ‖Q i j‖ ≤ M) := by
  have he := h.2.2.2.2
  unfold jetNorm at he
  have hd := disk_nonneg r u
  have h₀ := norm_nonneg (D 0)
  have h₁ := norm_nonneg (D 1)
  have h₂ := norm_nonneg (Q 0 0)
  have h₃ := norm_nonneg (Q 0 1)
  have h₄ := norm_nonneg (Q 1 0)
  have h₅ := norm_nonneg (Q 1 1)
  constructor
  · intro i
    fin_cases i <;> linarith!
  · intro i j
    fin_cases i <;> fin_cases j <;> linarith!

theorem weak_operator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hd : DistributionUnique) (hr : 0 < r) (i : Fin 2)
    (U : E →L[ℂ] Space) (V : E → Space)
    (h : ∀ x : E, WeakPartial r i (U x) (V x)) (hv : ∀ x, trim r (V x) = V x)
    {B : ℝ} (hb : ∀ x, ‖V x‖ ≤ B*‖x‖) :
    ∃ L : E →L[ℂ] Space, ∀ x, L x = V x := by
  have ha (x y : E) : V (x+y) = V x+V y := by
    have hs : WeakPartial r i (U (x+y)) (V x+V y : Space) := by
      rw [map_add]
      exact (h x).add (h y)
    exact (h _).unique hs hd hr (hv _) (by rw [map_add,hv,hv])
  have hm (a : ℂ) (x : E) : V (a • x) = a • V x := by
    have hs : WeakPartial r i (U (a • x)) (a • V x : Space) := by
      rw [map_smul]
      exact (h x).scale a
    exact (h _).unique hs hd hr (hv _) (by rw [map_smul,hv])
  let P : E →ₗ[ℂ] Space := {toFun := V, map_add' := ha, map_smul' := hm}
  exact ⟨P.mkContinuous B hb,fun _ ↦ rfl⟩

#print axioms WeakTwo.zero_extension
#print axioms Selected.coordinate
#print axioms weak_operator

end Helmholtz.Direct.Comparison
end
