import Helmholtz.P1S6Point
import Helmholtz.P1S6AdvanceError

/-! Section 6. Rapid forward propagation of local Fourier moments from a negligible section. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ι : Type*} {k X q B C D u : ι → ℝ} {d : ℕ} {A : ℝ}

theorem advance_mass_rapid {ψ χ : ℝ → ℂ} {w : ι → ℝ × ℝ → ℂ} {ξ r : ι → ℝ}
    (hk : ∀ i, 1 ≤ k i) (hx : ∀ i, k i ≤ X i) (hX : Growth k 2 X)
    (hA : 0 ≤ A) (hx' : ∀ i, X i ≤ ξ i^2) (hy : ∀ i, ξ i^2 ≤ A*X i)
    (hq : Growth k 1 q) (hξ : ∀ i, 2 ≤ ξ i)
    (he : ∀ i, Elliptic (q i) (ξ i) (X i) (tsupport (deriv χ)))
    (hξg : Growth k 1 ξ) (hseg : ∀ i, r i ∈ Icc (0:ℝ) π)
    (hinit : ∀ i, OnSection ψ χ (w i) (B i))
    (hp : Rapid k B) (hc : Growth k d C) (hd : Growth k d D)
    (hψ : Test ψ) (hχ : Test χ) (hw : ∀ i, Patch (w i))
    (hr : ∀ i, OnStrip ψ χ (helm (q i) (w i)) (B i))
    (hs : ∀ i, OnStrip ψ χ (w i) (C i))
    (ht : ∀ i, OnStrip ψ χ (dy (w i)) (D i)) :
    Rapid k (fun i => mass (row (ξ i) ψ (travel (r i) (mask χ (w i))))) := by
  apply Rapid.from_iterations (d:=3+(2+d*2)) hk hx (fun _ => mass_nonneg _)
  intro n
  have hu := (advanceError_growth n hk hX hA hξg hq hp hc hd).scale (cost_nonneg ψ χ (4*n+2))
  exact hu.mono (fun i => mul_nonneg (pow_nonneg (hX.nonneg i) _) (mass_nonneg _))
    (fun i => (hw i).strip_advance n hψ hχ ((hk i).trans (hx i)) hA (hx' i)
      (hy i) (hq.nonneg i) (hξ i) (he i) (hseg i) (hinit i) (hr i) (hs i) (ht i))


theorem Patch.travel_dmass {ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} (hw : Patch w)
    (hψ : Test ψ) (hχ : Test χ) (ξ : ℝ) {C D t : ℝ}
    (hs : OnStrip ψ χ w C) (hd : OnStrip ψ χ (dy w) D) (ht : t ∈ Icc (0:ℝ) π) :
    mass (deriv (row ξ ψ (travel t (mask χ w)))) ≤ cost ψ χ 0 * (3*C^2 + 2*D^2) := by
  have hv := hw.strip_energy hψ hχ ξ (X:=1) zero_le_one hs hd ht (Nat.le_refl 0) (Nat.le_refl 0)
  simp only [jet] at hv
  rw [travel_mask]
  norm_num at hv
  exact (dmass_le_energy (X:=1) le_rfl _).trans hv

variable {ψ χ : ℝ → ℂ}

theorem advance_point_rapid {ι : Type*} {k X q B C D ξ r y : ι → ℝ} {d : ℕ} {A : ℝ}
    {v : ι → ℝ × ℝ → ℂ}
    (hk : ∀ i, 1 ≤ k i) (hx : ∀ i, k i ≤ X i) (hX : Growth k 2 X)
    (hA : 0 ≤ A) (hx' : ∀ i, X i ≤ ξ i^2) (hy : ∀ i, ξ i^2 ≤ A*X i)
    (hq : Growth k 1 q) (hξ : ∀ i, 2 ≤ ξ i)
    (he : ∀ i, Elliptic (q i) (ξ i) (X i) (tsupport (deriv χ)))
    (hξg : Growth k 1 ξ) (hseg : ∀ i, r i ∈ Icc (0:ℝ) π)
    (hinit : ∀ i, OnSection ψ χ (v i) (B i))
    (hp : Rapid k B) (hc : Growth k d C) (hd : Growth k d D)
    (hψ : Test ψ) (hχ : Test χ) (hw : ∀ i, Patch (v i))
    (hr : ∀ i, OnStrip ψ χ (helm (q i) (v i)) (B i))
    (hs : ∀ i, OnStrip ψ χ (v i) (C i))
    (ht : ∀ i, OnStrip ψ χ (dy (v i)) (D i)) :
    Rapid k (fun i => ‖row (ξ i) ψ (travel (r i) (mask χ (v i))) (y i)‖) := by
  have hg := advance_mass_rapid hk hx hX hA hx' hy hq hξ he hξg hseg hinit hp hc hd hψ hχ hw hr hs ht
  have hu := ((((hc.pow 2).scale (by norm_num : (0:ℝ) ≤ 3)).add
    ((hd.pow 2).scale (by norm_num : (0:ℝ) ≤ 2))).scale
      (cost_nonneg ψ χ 0))
  exact pointwise_rapid hk (fun i => (((hw i).masked hχ).travel_patch _).row_test _ hψ)
    hg (hu.mono (fun _ => mass_nonneg _) (fun i => (hw i).travel_dmass hψ hχ _ (hs i) (ht i) (hseg i))) y


#print axioms advance_mass_rapid
#print axioms Patch.travel_dmass
#print axioms advance_point_rapid
end Helmholtz.Instability.P1Strip
