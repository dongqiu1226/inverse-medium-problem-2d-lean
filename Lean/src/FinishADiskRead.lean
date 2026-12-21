import FinishADiskJet

/-! Fix the representatives once, independently of the order of
differentiation. There are two Hilbert spaces at the endpoints. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProduct Real Classical
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Smoothing)
open Helmholtz.P1S4Local (cutoff truncate cutoff_mult final_cutoff)
open Helmholtz.HourD (Operators)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Direct.Cut (Synthesis)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2200000

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {χ η : ℝ → ℝ} {a b R S d k₀ A h E : ℝ}

def channel (D : Operators) (R h E : ℝ) (q : Plane → ℝ) : Synthesis :=
  if hw : Nonempty (Weights q) then survey R (Classical.choice hw) (D.V q (Real.sqrt E/h))
  else 0

def evaluation {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : H →L[ℂ] State) : Plane → H :=
  if h : ∃ u : Plane → H, Continuous u ∧
    ∀ f, ⇑(V f) =ᵐ[volume] fun x => inner ℂ (u x) f then h.choose else 0

theorem unique {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : H →L[ℂ] State} {u : Plane → H} (hu : Continuous u)
    (ha : ∀ f, ⇑(V f) =ᵐ[volume] fun x => inner ℂ (u x) f) :
    evaluation V = u := by
  have hex : ∃ v : Plane → H, Continuous v ∧
    ∀ f, ⇑(V f) =ᵐ[volume] fun x => inner ℂ (v x) f := ⟨u,hu,ha⟩
  rw [evaluation,dif_pos hex]
  funext x
  apply ext_inner_right ℂ
  intro f
  have he : (fun y => inner ℂ (hex.choose y) f) = (fun y => inner ℂ (u y) f) :=
    Measure.eq_of_ae_eq ((hex.choose_spec.2 f).symm.trans (ha f))
      (hex.choose_spec.1.inner (𝕜:=ℂ) continuous_const) (hu.inner (𝕜:=ℂ) continuous_const)
  exact congrFun he x

def Budget {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : H →L[ℂ] State) (j : ℕ) (h L : ℝ) :=
  letI := InnerProductSpace.rclikeToReal ℂ H
  ContDiff ℝ ∞ (evaluation V) ∧
  (∀ f, ⇑(V f) =ᵐ[volume] fun x => inner ℂ (evaluation V x) f) ∧
  ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (evaluation V) x‖ ≤ L*(h^(i+1))⁻¹

section
attribute [local instance] realSourceEvalRiesz probeGroup probeSpace

private def recoveryNorm (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ℝ := ‖recover H‖

private theorem recovery_nonneg (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : 0 ≤ recoveryNorm H := norm_nonneg (recover H)
end

theorem channel_budget (e : Homogeneous) (P : Physics Y G D S k₀ A d) (hr : 0 < R)
    (hs : 2*R < S) (hm : Smoothing m) (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ G)
    (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ∈ Icc (a^2) (b^2),
      Budget (channel D R h E (m h)) j h L := by
  obtain ⟨C,hC,hc⟩ := survey_bounds e P hr hs hm hg ha hab j
  obtain ⟨_,_,_,_,hw⟩ := weight_uniform hm
  have hn := recovery_nonneg CircleL2
  refine ⟨(1+recoveryNorm CircleL2)*C,by positivity,?_⟩
  filter_upwards [hc,hw,self_mem_nhdsWithin] with h hu hv hh E hE
  rw [channel,dif_pos hv.2.1]
  obtain ⟨⟨s,he⟩,hall⟩ := hu E hE (Classical.choice hv.2.1)
  have eq := unique (row_smooth s).continuous (reads s)
  refine ⟨contDiff_infty.mpr ?_,?_,?_⟩
  · intro n
    obtain ⟨_,s',_⟩ := hall n
    rw [unique (row_smooth s').continuous (reads s')]
    exact row_smooth s'
  · rw [eq]
    exact reads s
  rw [eq]
  exact row_estimate s hC hh he

def source (m : ℝ → Plane → ℝ) (η : ℝ → ℝ) (R h : ℝ) :=
  truncate 0 R * P1S4Resolvent.operator m η h 0

theorem source_budget (e : Interior) (hr : 0 < R)
    (hm : Smoothing m) (H : Profile η) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), Budget (source m η R h) j h C := by
  have hb := WFA0.band_rows hm (power_rows e hm) H
    ((WFA0.fixed_band hm (fixed_powers e hm) H).mono fun _ h => h 0)
  obtain ⟨C,hC,hc⟩ := WFA0.spatial_rows (final_cutoff hr)
    (Eventually.of_forall fun _ => ⟨fun _ => rfl,cutoff_mult hr 0⟩) hb j
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with h hs
  obtain ⟨u,hu,hi⟩ := hs
  unfold Budget source
  rw [unique hu.smooth.continuous hu.acts]
  exact ⟨hu.smooth,hu.acts,hi⟩

#print axioms channel_budget
#print axioms source_budget
end Helmholtz.Main.Evaluation
end
