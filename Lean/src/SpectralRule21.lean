import SphereInverse
/-! A common parameter box for smooth multipliers and every shifted
harmonic inverse, including unbounded shifts. The only singularity of
the rational family is outside the positive radial region. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : SphereChart E} {k : ℕ → ℝ} {M : Model ℂ} {a : ℝ} {Ψ : MicrolocalClass E}
set_option maxHeartbeats 2000000

def ParametricMultiplier (S : SphereChart E) (k : ℕ → ℝ) (r : PhasePt → ℝ)
    (Ψ : MicrolocalClass E) :=
  ∀ g : ℝ × ℝ × ℝ → ℝ, (∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
    ∀ z : ℝ, 0 < z → ContDiffAt ℝ ∞ g (u,v,z)) →
  ∀ u v : ℕ → ℝ, (∀ n, u n ∈ Icc (0:ℝ) 1) → (∀ n, v n ∈ Icc (0:ℝ) 1) →
  (∃ B : ℝ, ∀ n j : ℕ, |g (u n,v n,((j:ℝ)+1/2)/k n)| ≤ B) →
  ∀ C : Family E, (∀ n j : ℕ, ∀ w ∈ S.D j, C n w = (g (u n,v n,((j:ℝ)+1/2)/k n):ℂ) • w) →
  ∀ Q, Ψ.admissible Q →
    let P := fun n => (Q n).comp (C n)
    Ψ.admissible P ∧ Ψ.support P ⊆ Ψ.support Q ∧
      ∀ x ∈ Ψ.core Q, (∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ U, g (u n,v n,r y) = 1) →
        x ∈ Ψ.core P

private def shiftedSymbol (p : ℝ × ℝ × ℝ) := p.1 * p.2.1 / (1-p.2.1 + p.2.1*p.2.2)

private theorem shift_smooth (u : ℝ) (_ : u ∈ Icc (0:ℝ) 1)
    (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (z : ℝ) (hz : 0 < z) :
    ContDiffAt ℝ ∞ shiftedSymbol (u,v,z) := by
  have pos : 0 < 1-v+v*z := by
    rcases hv.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hv.2) (mul_pos h hz)
  unfold shiftedSymbol
  apply ContDiffAt.div
  · fun_prop
  · fun_prop
  exact pos.ne'

private theorem shifted_identity {k b : ℝ} (hk : 1 ≤ k) (hb : 0 ≤ b) (j : ℕ) :
    shiftedSymbol (k⁻¹,k/(k+b),((j:ℝ)+1/2)/k) = ((j:ℝ)+1/2+b)⁻¹ := by
  have hp := zero_lt_one.trans_le hk
  have h : 0 < k+b := by positivity
  have he : 0 < (j:ℝ)+1/2+b := by positivity
  unfold shiftedSymbol
  dsimp
  rw [show 1-k/(k+b)+k/(k+b)*(((j:ℝ)+1/2)/k) = ((j:ℝ)+1/2+b)/(k+b) by
    field_simp; ring]
  field_simp

theorem ParametricMultiplier.inverse {r : PhasePt → ℝ}
    (h : ParametricMultiplier S k r Ψ) (hk : ∀ n, 1 ≤ k n) : ResolventProduct S Ψ := by
  intro b hb L hL Q hQ
  let v := fun n => k n / (k n+b n)
  have hp (n) := zero_lt_one.trans_le (hk n)
  have hu (n) : scale k n ∈ Icc (0:ℝ) 1 :=
    ⟨(inv_pos.mpr (hp n)).le,inv_le_one_of_one_le₀ (hk n)⟩
  have hv (n) : v n ∈ Icc (0:ℝ) 1 := by
    have hy := hp n
    have hx := hb n
    exact ⟨div_nonneg hy.le (by positivity),div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have bound : ∃ B : ℝ, ∀ n j : ℕ, |shiftedSymbol (scale k n,v n,((j:ℝ)+1/2)/k n)| ≤ B := by
    refine ⟨2,?_⟩
    intro n j
    rw [show scale k n = (k n)⁻¹ from rfl,show v n = k n/(k n+b n) from rfl,
      shifted_identity (hk n) (hb n)]
    have ht := hb n
    rw [abs_of_pos (by positivity),← one_div,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have action (n j : ℕ) (w : E) (hw : w ∈ S.D j) :
      L n w = (shiftedSymbol (scale k n,v n,((j:ℝ)+1/2)/k n):ℂ) • w := by
    change L n w = (shiftedSymbol ((k n)⁻¹,k n/(k n+b n),((j:ℝ)+1/2)/k n):ℂ) • w
    rw [shifted_identity (hk n) (hb n),Complex.ofReal_inv,Complex.ofReal_add,hL n j w hw]
    rfl
  have H := h shiftedSymbol shift_smooth (scale k) v hu hv bound L action Q hQ
  exact ⟨H.1,H.2.1⟩

theorem ParametricMultiplier.fixed {r : PhasePt → ℝ} (h : ParametricMultiplier S k r Ψ)
    {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    {C : Family E} (ha : SpectralAction S k χ C) {Q : Family E} (hq : Ψ.admissible Q) :
    let P := fun n => (Q n).comp (C n)
    Ψ.admissible P ∧ Ψ.support P ⊆ Ψ.support Q ∧
    ∀ x ∈ Ψ.core Q, (∀ᶠ y in 𝓝 x, χ (r y) = 1) → x ∈ Ψ.core P := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hc.continuous.continuousOn
  have hχ (z) : |χ z| ≤ |B| := by
    by_cases h₀ : χ z = 0
    · simp [h₀]
    simpa only [Real.norm_eq_abs] using (hB z (subset_tsupport _ h₀)).trans (le_abs_self _)
  let g : ℝ × ℝ × ℝ → ℝ := fun p => χ p.2.2
  have hg : ContDiff ℝ ∞ g := hc.comp (contDiff_snd.comp contDiff_snd)
  have z (_ : ℕ) : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have H := h g (fun _ _ _ _ _ _ => hg.contDiffAt) (fun _ => 0) (fun _ => 0)
    z z ⟨|B|,fun _ _ => hχ _⟩ C ha Q hq
  exact ⟨H.1,H.2.1,fun x hx he => H.2.2 x hx
    ⟨{y | χ (r y) = 1},he,Eventually.of_forall fun _ _ hy => hy⟩⟩

theorem ParametricMultiplier.functional
    (h : ParametricMultiplier S k (fun x => radialNorm M x / a) Ψ) :
    FunctionalSymbol S M a k Ψ := by
  intro χ hc hs _ C ha Q hq
  have H := h.fixed hc hs ha hq
  exact ⟨H.1,H.2.2⟩

#print axioms ParametricMultiplier.inverse
#print axioms ParametricMultiplier.functional
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
