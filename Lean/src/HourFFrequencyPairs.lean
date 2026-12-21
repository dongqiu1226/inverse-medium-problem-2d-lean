import HourFTransit

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Compact-frequency part of the pairing argument. The alternatives
"one Fourier sample is rapid" depend on the base point and frequency.
Compact induction is performed before any smooth spatial multiplier
is chosen, keeping the same multiplier in the Fourier integral. -/

variable {N k t : ℕ → ℝ} {A : Op ℂ LocalOp} {u v : ℕ → Waves area}
    {x : ℂ} {U : Set ℂ}

def cross (φ ψ : C(ℂ,ℝ)) (s : ℝ) (u v : Waves area) (ξ : ℂ) :=
  sample φ s (-ξ) u * sample ψ s ξ v

theorem probe_norm (φ : C(ℂ,ℝ)) (s : ℝ) (ξ : ℂ) :
    ‖embed area (probe φ s ξ)‖ ≤ ‖embed area (value φ)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [embed_ae area (probe φ s ξ),embed_ae area (value φ)] with x hx hy
  rw [hx,hy]
  change ‖(φ (coordinates x):ℂ) * Complex.exp _‖ ≤ ‖(φ (coordinates x):ℂ)‖
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem sample_growth (φ : C(ℂ,ℝ)) (hu : Moderate t u) :
    ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ ξ, ‖sample φ (t n) ξ (u n)‖ ≤ C*(t n^l)⁻¹ := by
  obtain ⟨l,C,hC,H⟩ := hu
  refine ⟨l,‖embed area (value φ)‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
  filter_upwards [H] with n hn
  intro ξ
  rw [mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (probe_norm φ _ _) hn
    (norm_nonneg _) (norm_nonneg _))

def UniformRapid (t : ℕ → ℝ) (U : Set ℂ) (w : ℕ → ℂ → ℂ) :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ ξ ∈ U, ‖w n ξ‖ ≤ C*t n^d

theorem uniform_product (ht : ∀ n, 0 < t n) {f g z : ℕ → ℂ → ℂ}
    (he : ∀ n ξ, ‖z n ξ‖ = ‖f n ξ‖ * ‖g n ξ‖)
    (hf : UniformRapid t U f)
    (hg : ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ ξ, ‖g n ξ‖ ≤ C*(t n^l)⁻¹) :
    UniformRapid t U z := by
  obtain ⟨l,C,hC,hg⟩ := hg
  intro d
  obtain ⟨D,hf⟩ := hf (d+l)
  refine ⟨D*C,?_⟩
  filter_upwards [hg,hf] with n hg hf
  intro ξ hξ
  have hh := ht n
  rw [he]
  refine (mul_le_mul (hf _ hξ) (hg _) (norm_nonneg _) ((norm_nonneg _).trans (hf _ hξ))).trans_eq ?_
  rw [pow_add]
  field_simp <;> ring

def PairWindow (t : ℕ → ℝ) (u v : ℕ → Waves area) (x : ℂ) (U : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ φ ψ : C(ℂ,ℝ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
    HasCompactSupport φ → HasCompactSupport ψ → Function.support φ ⊆ Metric.ball x r →
    Function.support ψ ⊆ Metric.ball x r →
    UniformRapid t U (fun n => cross φ ψ (t n) (u n) (v n))

theorem pair_window (d : Mesh N k) (hL : Localization A) (hu : Moderate (scale k) u)
    (hv : Moderate (scale k) v) (hd : ‖x‖ < 4) (hU : IsCompact U)
    (hgap : ∀ ξ, (x,ξ) ∈ WF A (scale k) v → (x,-ξ) ∉ WF A (scale k) u) :
    PairWindow (scale k) u v x U := by
  refine hU.induction_on (p:=PairWindow (scale k) u v x) ?_ ?_ ?_ ?_
  · exact ⟨1,zero_lt_one,fun _ _ _ _ _ _ _ _ _ =>
      ⟨0,Eventually.of_forall fun _ _ h => False.elim h⟩⟩
  · rintro V W hvw ⟨r,hr,H⟩
    refine ⟨r,hr,fun φ ψ hφ hψ hφ' hψ' h₁ h₂ j => ?_⟩
    obtain ⟨C,hC⟩ := H φ ψ hφ hψ hφ' hψ' h₁ h₂ j
    exact ⟨C,hC.mono fun n hn ξ hξ => hn _ (hvw hξ)⟩
  · rintro V W ⟨r,hr,H⟩ ⟨s,hs,H'⟩
    refine ⟨min r s,lt_min hr hs,fun φ ψ hφ hψ hφ' hψ' h₁ h₂ j => ?_⟩
    obtain ⟨C,hC⟩ := H φ ψ hφ hψ hφ' hψ'
      (h₁.trans (Metric.ball_subset_ball (min_le_left _ _)))
      (h₂.trans (Metric.ball_subset_ball (min_le_left _ _))) j
    obtain ⟨D,hD⟩ := H' φ ψ hφ hψ hφ' hψ'
      (h₁.trans (Metric.ball_subset_ball (min_le_right _ _)))
      (h₂.trans (Metric.ball_subset_ball (min_le_right _ _))) j
    refine ⟨max C D,?_⟩
    filter_upwards [hC,hD] with n hC hD
    intro ξ hξ
    rcases hξ with hξ|hξ
    · exact (hC _ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (d.pos n).le _))
    exact (hD _ hξ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (d.pos n).le _))
  intro ξ _
  by_cases hw : (x,ξ) ∈ WF A (scale k) v
  · obtain ⟨r,hr,H⟩ := (hL _ d.pos d.anti d.zero _ hu (x,-ξ) hd).mp (hgap ξ hw)
    refine ⟨Metric.ball ξ r,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),r,hr,?_⟩
    intro φ ψ hφ hψ hφ' hψ' h₁ h₂
    refine uniform_product d.pos (f:=fun n p => sample φ (scale k n) (-p) (u n))
      (g:=fun n p => sample ψ (scale k n) p (v n))
      (fun n p => norm_mul _ _) ?_ (sample_growth ψ hv)
    intro j
    obtain ⟨C,hC⟩ := H _ hφ hφ' h₁ j
    exact ⟨C,hC.mono fun n hn p hp => hn _ (by simpa [Metric.mem_ball] using hp)⟩
  obtain ⟨r,hr,H⟩ := (hL _ d.pos d.anti d.zero _ hv (x,ξ) hd).mp hw
  refine ⟨Metric.ball ξ r,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),r,hr,?_⟩
  intro φ ψ hφ hψ hφ' hψ' h₁ h₂
  refine uniform_product d.pos (g:=fun n p => sample φ (scale k n) (-p) (u n))
    (f:=fun n p => sample ψ (scale k n) p (v n))
    (fun n p => by rw [cross,norm_mul,mul_comm]) (H _ hψ hψ' h₂) ?_
  obtain ⟨l,C,hC,hg⟩ := sample_growth φ hu
  exact ⟨l,C,hC,hg.mono fun n hn p => hn (-p)⟩

theorem UniformRapid.integral {w : ℕ → ℂ → ℂ} (hw : UniformRapid t U w)
    (hc : IsCompact U) : Negligible t (fun n => ∫ ξ in U, w n ξ) := by
  intro j
  obtain ⟨C,hC⟩ := hw j
  refine ⟨C * volume.real U,?_⟩
  filter_upwards [hC] with n hn
  exact (norm_setIntegral_le_of_norm_le_const hc.measure_lt_top hn).trans_eq (by ring)

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
