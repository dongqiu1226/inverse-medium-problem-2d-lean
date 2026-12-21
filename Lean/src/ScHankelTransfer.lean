import ScHankelWeight

/-!
Lemma 4.3, lines 930–937. Integration of the weighted error
against the actual outgoing or incoming free kernel. The input
witness is the conjugated, polynomially weighted source. The
uniform estimate consumes an extra 3/2 in the requested order.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


def freeAction (h σ : ℝ) (G : ℝ → ℂ) (g : Plane → ℂ) (x : Plane) :=
  ∫ y, freeHankel h σ G x y * g y

def weightedSource (L : ℝ) (g : Plane → ℂ) (u : Signal) : Prop :=
  ∀ᵐ y ∂(volume : Measure Plane), (decayWeight L y : ℂ) * conj (u y) = g y

theorem transfer_weighted {L h σ C : ℝ} {G : ℝ → ℂ}
    {g : Plane → ℂ} {x : Plane} {u w : Signal}
    (hu : weightedSource L g u)
    (hw : ∀ᵐ y ∂(volume : Measure Plane),
      w y = (decayWeight L y : ℂ) * freeHankel h σ G x y)
    (hb : ‖w‖ ≤ C * h^(-3/2:ℝ)) :
    Integrable (fun y ↦ freeHankel h σ G x y * g y) ∧
      ‖freeAction h σ G g x‖ ≤ C*h^(-3/2:ℝ)*‖u‖ := by
  have he : (fun y ↦ inner ℂ (u y) (w y)) =ᵐ[volume]
      fun y ↦ freeHankel h σ G x y * g y := by
    filter_upwards [hu,hw] with y hy hw'
    change w y * conj (u y) = _
    rw [hw',← hy]
    ring
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) u w).congr he,?_⟩
  rw [freeAction,← integral_congr_ae he,← L2.inner_def]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem uniform_free_error {ι : Type*} {L A R : ℝ}
    (hl : 1/2 < L) (ha : 0 ≤ A) (hr : 0 ≤ R)
    (σ : ι → ℝ) (G : ι → ℝ → ℝ → ℂ)
    (g : ι → ℝ → Plane → ℂ) (u : ι → ℝ → Signal)
    (hσ : ∀ i, |σ i| = 1)
    (hb : ∀ i h, 0 < h → HankelBounds (G i h) h A)
    (hu : ∀ i h, 0 < h → weightedSource L (g i h) (u i h))
    (he : UniformRapid (fun i h ↦ ‖u i h‖)) :
    UniformRapid (fun z : ι × {x : Plane // ‖x‖ ≤ R} ↦ fun h ↦
      ‖freeAction h (σ z.1) (G z.1 h) (g z.1 h) z.2.1‖) := by
  obtain ⟨C,hC,hbound⟩ := weighted_hankel hl hr ha
  intro M hM
  obtain ⟨B,H,hB,hH,hgain⟩ := he (M+3/2) (by linarith)
  refine ⟨C*B,H,by positivity,hH,?_⟩
  rintro ⟨i,x,hx⟩ h hh hs
  obtain ⟨w,hw,hW⟩ := hbound h hh _ (hb i h hh) _ (hσ i) x hx
  refine (transfer_weighted (hu i h hh) hw hW).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (hgain i h hh hs) (by positivity :
    0 ≤ C*h^(-3/2:ℝ))).trans_eq ?_
  rw [show C*h^(-3/2:ℝ)*(B*h^(M+3/2)) =
    C*B*(h^(-3/2:ℝ)*h^(M+3/2)) by ring,← Real.rpow_add hh]
  ring_nf

#print axioms transfer_weighted
#print axioms uniform_free_error

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
