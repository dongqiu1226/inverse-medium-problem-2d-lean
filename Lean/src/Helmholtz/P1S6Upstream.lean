import Helmholtz.P1S6WaveDiff
import Helmholtz.P1S6Oriented
import Helmholtz.P1S6IMSIteration

/-! Lemma 6.2, lines 2310–2332. Class C. An upstream observation at a positive distance from the emitting half-plane has rapidly decreasing L² mass. There is no separate large-momentum hypothesis. -/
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

def Quiet (t : ℕ → ℝ) (u : ℕ → Waves area) (x : ℂ) :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.closedBall x ρ → Negligible t (fun i => spatial φ (u i))

theorem no_return (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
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
    {x : ℂ} (hd : ‖x‖ ≤ 1/2) (hi : InStrip e d x a b w)
    {r : ℝ} (hx : σ * inner ℝ e x < r)
    (hside : ∀ i, ∀ᵐ z ∂area, σ * inner ℝ e (coordinates z) < r → u i z = 0) :
    Quiet t (fun i => R M (F i) (u i)) x := by
  let U := {z : ℂ | σ * inner ℝ e z < r}
  let D := U ∩ Metric.ball (0:ℂ) 1
  have hU : IsOpen U := isOpen_lt (show Continuous (fun z : ℂ => σ * inner ℝ e z)
    from by fun_prop) continuous_const
  have hD : IsOpen D := hU.inter Metric.isOpen_ball
  have hDx : x ∈ D := ⟨hx,by rw [Metric.mem_ball,dist_zero_right];linarith⟩
  have hclos : closure D ⊆ Metric.ball (0:ℂ) 4 :=
    (closure_minimal (show D ⊆ Metric.closedBall (0:ℂ) 1 from
      fun _ hz => Metric.ball_subset_closedBall hz.2) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by norm_num : (1:ℝ) < 4))
  have hsep : ∀ y ∈ WF A t u, ‖y.1‖ ≤ 5/2 → σ * inner ℝ e x < σ * inner ℝ e y.1 := by
    intro y hy hh
    apply hx.trans_le
    by_contra! h
    exact (hL t ht ha hl u hm y (by linarith)).mpr (silent_on hU h hside) hy
  have hsil (ξ : ℂ) : (x,ξ) ∉ WF A t (fun i => R M (F i) (u i)) :=
    upstream (x:=(x,ξ)) M lee bg hb ht ht' hl ha hk hr hw hz hp hB hu hf hg hs hσ hlc hsrc hm hcone hd hi hsep
  have hm' : Moderate t (fun i => R M (F i) (u i)) :=
    hm.act (R:=fun i => R M (F i)) ht (d:=1) (by norm_num : (0:ℝ) ≤ 93)
      (fun i => by rw [pow_one];exact (background_eq M bg hb (ht i) (ht' i) (hg i)).2)
  have hz' (i : ℕ) : ∀ᵐ z ∂area, coordinates z ∈ D → u i z = 0 :=
    (hside i).mono fun z hz' hw' => hz' hw'.1
  exact energy_iteration M bg ht ht' hm'
    (fun i => background_weak M bg hb (ht i) (ht' i) (hg i) hu (hf i) _) h₁ h₂ h₃
    hD hclos hDx hz' (uniform_window ht ha hl hL hm' (by linarith)
      (show IsCompact freqBall from isCompact_closedBall _ _) (fun ξ _ => hsil ξ))


#print axioms Quiet
#print axioms no_return
end Cone
end Helmholtz.Instability.P1HS

