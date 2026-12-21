import Helmholtz.P1S6EarlierPatch
import Helmholtz.P1S6LocalCompare
import Helmholtz.P1S6PatchEmitter

/-! TeX 2445–2458. The common source need only agree locally. The
comparison in wavefront set, compact-frequency estimate, energy iteration
and final oscillatory multiplication are performed on the same fields.
This covers both the diagonal and the first strict transition, without
any restriction on the large-momentum tail or on the upper frequency. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter TestSpace

variable (M : Model ℂ) (lee : LeeFlow (Phase ℂ))
  {t : ℕ → ℝ} {u v g f : ℕ → Waves area} {A : Op ℂ LocalOp}
  {e d : ℂ} {a b w c σ r : ℝ}

theorem compare_patch (bg : M.Background) (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1)
    (ha : StrictAnti t) (hl : Tendsto t atTop (𝓝 0))
    (hp : LocalPrinciple A lee) (hL : Localization A)
    (hs : M.Channel e d a b w c) (hσ : |σ| = 1) (hr : r ∈ Ioo a b)
    (hdisc : ∀ z, InStrip e d z a b w → ‖z‖ ≤ 5/2)
    (hu : Moderate t u) (hv : Moderate t v) (hf : Moderate t f) (hg : Moderate t g)
    (he : ∀ i, Weak insertTest (freeDifferential (t i)) (baseOp area coordinates M) (u i) (f i))
    (he' : ∀ i, Weak insertTest (freeDifferential (t i)) (baseOp area coordinates M) (v i) (g i))
    (hsrc : ∀ i, ∀ᵐ z ∂area, InStrip e d (coordinates z) a b w → f i z = g i z)
    (hs₀ : ∀ y : ℂ × ℂ, InStrip e d y.1 a b w → c ≤ σ * inner ℝ e y.2 →
      inner ℝ e y.1 = r → y ∉ WF A t u ∧ y ∉ WF A t v)
    (h₁ : InteriorRegularity) (h₂ : GreenTesting) (h₃ : GradientPlancherel)
    (du : Directional M A t u e d a b w σ c)
    (dv : Directional M A t v e d a b w σ c)
    (P : Model ℂ) (hP : PatchInside e d a b w P)
    (hside : ∀ x ∈ tsupport P.χ, σ*r < σ*inner ℝ e x) (N : ℕ → ℝ) :
    Negligible t (fun i => emit P N u i - emit P N v i) := by
  have hd := hu.sub hv ht ht'
  let D := {z : ℂ | InStrip e d z a b w} ∩ Metric.ball (0:ℂ) 1
  have hD : IsOpen D := (strip_open e d a b w).inter Metric.isOpen_ball
  have hclos : closure D ⊆ Metric.ball (0:ℂ) 4 :=
    (closure_minimal (show D ⊆ Metric.closedBall (0:ℂ) 1 from
      fun _ hz => Metric.ball_subset_closedBall hz.2) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by norm_num : (1:ℝ) < 4))
  have hzero (i : ℕ) : ∀ᵐ z ∂area, coordinates z ∈ D → (f i - g i : Waves area) z = 0 := by
    filter_upwards [Lp.coeFn_sub (f i) (g i),hsrc i] with z hz hh
    intro hz'
    rw [hz,Pi.sub_apply,hh hz'.1,sub_self]
  have hwe (i : ℕ) : Weak insertTest (freeDifferential (t i)) (baseOp area coordinates M)
      (u i - v i) (f i - g i) := by
    intro φ
    rw [inner_sub_right,inner_sub_right,he i φ,he' i φ]
  suffices Negligible t (fun i => waveOp area coordinates P (N i) (u i - v i)) by
    simpa only [emit,map_sub] using this
  apply captured_wave P N
  apply capture_compact P.cc
  intro x hx
  obtain ⟨h₀,hi⟩ := hP _ hx
  have hDx : x ∈ D := ⟨hi,by rw [Metric.mem_ball,dist_zero_right];linarith⟩
  have hsx (ξ : ℂ) : (x,ξ) ∉ WF A t (fun i => u i - v i) := by
    intro h
    have hxu : ‖(x,ξ).1‖ < 4 := by dsimp; linarith
    have hd' : c ≤ σ * inner ℝ e ξ := by
      rcases wf_sub ht ht' ha hl hL hu hv hxu h with hh | hh
      · exact (du _ hh h₀ hi).2
      · exact (dv _ hh h₀ hi).2
    exact Cone.compare M lee bg ht ht' ha hl hp hL hs hσ hr hdisc hu hv hf hg he he'
      hsrc hs₀ (x:=(x,ξ)) hi hd' (hside x hx) h
  exact energy_iteration M bg ht ht' hd hwe h₁ h₂ h₃ hD hclos hDx hzero
    (uniform_window ht ha hl hL hd (by linarith)
      (show IsCompact freqBall from isCompact_closedBall _ _) (fun ξ _ => hsx ξ))

#print axioms compare_patch
end Helmholtz.Instability.P1HS.Cone.WFC1

