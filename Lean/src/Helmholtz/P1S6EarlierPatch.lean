import Helmholtz.P1S6CutCover

/-! Lemma 6.2, lines 2310–2332. Class C. A genuine observation ripple applied after the outgoing inverse is rapidly decreasing on every earlier patch. The observation frequency is arbitrary and the orientation may be reversed. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone

open Hankel
variable (M : Model ℂ) (lee : LeeFlow (Phase ℂ))
  {t : ℕ → ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  {F : ℕ → LocalOp} {u : ℕ → Waves area} {A : Op ℂ LocalOp}
variable {e d : ℂ} {a b w c σ l : ℝ}

theorem captured_wave (P : Model ℂ) (N : ℕ → ℝ) (hc : Captured t u (tsupport P.χ)) :
    Negligible t (fun i => waveOp area coordinates P (N i) (u i)) := by
  obtain ⟨φ,hφ,h⟩ := hc
  obtain ⟨z,hz⟩ := P.sc.continuous.norm.exists_forall_ge_of_hasCompactSupport P.cc.norm
  have hb (i : ℕ) : ‖waveOp area coordinates P (N i)‖ ≤ ‖P.χ z‖ := by
    apply pointwise_bound area _ (norm_nonneg _)
    intro y
    change ‖(P.Q (N i) (coordinates y):ℂ)‖ ≤ _
    rw [Complex.norm_real,Q,ripple,norm_mul,Real.norm_eq_abs (Real.cos _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hz _)
  have hp := h.bounded (R:=fun i => waveOp area coordinates P (N i)) (norm_nonneg _) hb
  have he (i : ℕ) : waveOp area coordinates P (N i) (spatial φ (u i)) =
      waveOp area coordinates P (N i) (u i) := by
    unfold waveOp spatial
    let q := waveValue coordinates P (N i)
    apply Lp.ext
    filter_upwards [pointwise_ae area q (pointwise area (value φ) (u i)),
      pointwise_ae area (value φ) (u i),pointwise_ae area q (u i)] with y hy hv hs
    unfold q at *
    rw [hy,hv,hs]
    by_cases h : coordinates y ∈ tsupport P.χ
    · have h₁ : value φ y = 1 := by simp [value,hφ _ h]
      rw [h₁,one_mul]
    have h₂ : waveValue coordinates P (N i) y = 0 := by
      simp [waveValue,(P.q_locally_zero h _).1]
    rw [h₂,zero_mul,zero_mul]
  simp_rw [he] at hp
  exact hp

theorem earlier_patch (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hl : Tendsto t atTop (𝓝 0)) (ha : StrictAnti t)
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hz : ZeroEstimate A) (hp : LocalPrinciple A lee)
    (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i, GPSDirect (t i) (F i))
    (hs : M.Channel e d a b w c) (hσ : |σ| = 1) (hlc : c ≤ l)
    (hsrc : ∀ i, sourceCut (u i) = u i) (hm : Moderate t u)
    (hcone : ∀ y ∈ WF A t u, ‖y.1‖ ≤ 5/2 →
      InStrip e d y.1 a b w ∧ M.Char y ∧ l ≤ σ * inner ℝ e y.2)
    (hL : Localization A) (h₁ : InteriorRegularity) (h₂ : GreenTesting) (h₃ : GradientPlancherel)
    {r : ℝ} (hside : ∀ i, ∀ᵐ z ∂area, σ * inner ℝ e (coordinates z) < r → u i z = 0)
    (P : Model ℂ) (N : ℕ → ℝ)
    (hobs : ∀ x ∈ tsupport P.χ, ‖x‖ ≤ 1/2 ∧ InStrip e d x a b w ∧ σ * inner ℝ e x < r) :
    Negligible t (fun i => waveOp area coordinates P (N i) (R M (F i) (u i))) := by
  apply captured_wave P N
  apply capture_compact P.cc
  intro x hx
  obtain ⟨hd,hi,ho⟩ := hobs x hx
  exact no_return M lee bg hb ht ht' hl ha hk hr hw hz hp hB hu hf hg hs hσ hlc hsrc hm hcone hL h₁ h₂ h₃ hd hi ho hside


#print axioms captured_wave
#print axioms earlier_patch
end Cone
end Helmholtz.Instability.P1HS

