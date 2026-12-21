import Helmholtz.P1S6Sobolev

/-! Section 6. Polynomial derivative control for the reflected Fourier defect. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {f g ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ}

theorem Test.reflected_deriv (hf : Test f) :
    deriv (fun y => f (-y)) = fun y => -deriv f (-y) := by
  funext y
  simpa only [neg_one_smul,Function.comp_def] using!
    (((hf.smooth.differentiable (by simp) (-y)).hasDerivAt.scomp
      y (hasDerivAt_id' y).neg).deriv)

theorem Test.turn_dmass (hf : Test f) (hg : Test g) (q : ℝ) :
    mass (deriv (fun y => f (-y) - phase q * g y)) ≤
      2 * mass (deriv f) + 2 * mass (deriv g) := by
  have hh : deriv (fun y => f (-y) - phase q * g y) =
      fun y => (-1:ℂ) * deriv f (-y) - phase q * deriv g y := by
    funext y
    have he := (((hf.reflected.smooth.differentiable (by simp) y).hasDerivAt).sub
      (((hg.smooth.differentiable (by simp) y).hasDerivAt).const_mul (phase q))).deriv
    rw [hf.reflected_deriv] at he
    rw [neg_one_mul]
    exact he
  rw [hh]
  have ht := (hf.d.reflected.mul_const (-1)).mass_sub (hg.d.mul_const (phase q))
  rw [mass_scale,mass_scale,mass_flip,phase_norm] at ht
  simpa using ht

theorem Patch.strip_dmass (hw : Patch w) (hψ : Test ψ) (hχ : Test χ)
    (q ξ : ℝ) {C D : ℝ} (hs : OnStrip ψ χ w C) (hd : OnStrip ψ χ (dy w) D) :
    mass (deriv (row ξ ψ (delta q (mask χ w)))) ≤
      4*cost ψ χ 0 * (3*C^2 + 2*D^2) := by
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) π) :
      mass (deriv (row ξ ψ (travel t (mask χ w)))) ≤
        cost ψ χ 0 * ((1+2)*C^2 + 2*D^2) := by
    have hv := hw.strip_energy hψ hχ ξ (X:=1) zero_le_one hs hd ht
      (Nat.le_refl 0) (Nat.le_refl 0)
    simp only [jet] at hv
    rw [travel_mask]
    exact (dmass_le_energy (X:=1) le_rfl _).trans hv
  have hb := ha 0 (left_mem_Icc.mpr Real.pi_pos.le)
  rw [show travel 0 (mask χ w) = mask χ w by funext z; simp [travel]] at hb
  have hc := hw.masked hχ
  have hu := ((hc.travel_patch π).row_test ξ hψ).turn_dmass (hc.row_test ξ hψ) q
  rw [hc.row_delta q ξ hψ]
  linarith [ha π (right_mem_Icc.mpr Real.pi_pos.le)]

theorem strip_point_rapid {ι : Type*} {k X q B C D ξ y : ι → ℝ} {d : ℕ} {A : ℝ}
    {v : ι → ℝ × ℝ → ℂ}
    (hk : ∀ i, 1 ≤ k i) (hx : ∀ i, k i ≤ X i) (hX : Growth k 2 X)
    (hA : 0 ≤ A) (hx' : ∀ i, X i ≤ ξ i^2) (hy : ∀ i, ξ i^2 ≤ A*X i)
    (hq : Growth k 1 q) (hξ : ∀ i, 2 ≤ ξ i)
    (he : ∀ i, Elliptic (q i) (ξ i) (X i) (tsupport (deriv χ)))
    (hp : Rapid k B) (hc : Growth k d C) (hd : Growth k d D)
    (hψ : Test ψ) (hχ : Test χ) (hw : ∀ i, Patch (v i))
    (hr : ∀ i, OnStrip ψ χ (helm (q i) (v i)) (B i))
    (hs : ∀ i, OnStrip ψ χ (v i) (C i))
    (ht : ∀ i, OnStrip ψ χ (dy (v i)) (D i)) :
    Rapid k (fun i => ‖row (ξ i) ψ (delta (q i) (mask χ (v i))) (y i)‖) := by
  have hg := strip_mass_rapid hk hx hX hA hx' hy hq hξ he hp hc hd hψ hχ hw hr hs ht
  have hu := ((((hc.pow 2).scale (by norm_num : (0:ℝ) ≤ 3)).add
    ((hd.pow 2).scale (by norm_num : (0:ℝ) ≤ 2))).scale
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (cost_nonneg ψ χ 0)))
  exact pointwise_rapid hk (fun i => (((hw i).masked hχ).delta_patch _).row_test _ hψ)
    hg (hu.mono (fun _ => mass_nonneg _) (fun i => (hw i).strip_dmass hψ hχ _ _ (hs i) (ht i))) y

#print axioms Test.reflected_deriv
#print axioms Test.turn_dmass
#print axioms Patch.strip_dmass
#print axioms strip_point_rapid
end Helmholtz.Instability.P1Strip
