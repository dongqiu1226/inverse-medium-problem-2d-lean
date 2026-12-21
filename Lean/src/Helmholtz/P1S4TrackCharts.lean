import Helmholtz.P1S4ZoomUnique
import Helmholtz.P1S4DiagonalTrack
import Helmholtz.P1S4Selection
import Helmholtz.P1S4Gap
import Helmholtz.P1S4ZoomEnergy
import Helmholtz.P1S4NormTrack
import Helmholtz.P1S4TrackGain
import Helmholtz.P1S4Global
import Helmholtz.P1S4ShortOne

/-! Lemma 4.4, C. Every active frequency in the symbol
at the exact observation point misses the spatial origin by
a fixed amount in the rescaled coordinates. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1Path
namespace Helmholtz.P1S4Local

variable {R D ε e : ℝ} {m : ℝ → Plane → ℝ} {b : Symbol} {Ψ : ℝ → Flow}

theorem inward_bound {L ε t s : ℝ} {x y ξ v : Plane} (F : Flow)
    (hL : 0 < L) (hv : y + L • v = x) (ht : L*t = s)
    (hs : ε*L ≤ ‖(F (-s) (x,ξ)).1-y‖) :
    ε ≤ ‖(inward y L (F (L*(-t)) (outward y L (v,ξ)))).1‖ := by
  simp only [outward,inward,hv,mul_neg,ht,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hL).le]
  exact (le_inv_mul_iff₀ hL).mpr ((mul_comm L ε).le.trans hs)

theorem rescaled_miss (p : Track R D) (hs : missed m b ε e (p e))
    (hΨ : ∀ z, Trajectory (m ((p e).h e)) z (fun t => Ψ ((p e).h e) t z))
    {ξ : Plane} (hξ : b (p e).x ξ ≠ 0) :
    ε ≤ ‖(rescale Ψ p e (-(p e).span) ((p e).center,ξ)).1‖ := by
  have h := hs ξ hξ _ (hΨ ((p e).x,ξ))
  exact inward_bound (Ψ ((p e).h e)) (p e).positive (p e).physical (p e).recover h

#print axioms inward_bound
#print axioms rescaled_miss
end Helmholtz.P1S4Local
end

/-! Lemmas 4.2 and 4.4, C. Equicontinuity of the physical
flows uniformly in bounded time on compact phase sets away
from zero momentum. The eventual radius is fixed before h. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1Path
open Helmholtz.P1S4Selection Helmholtz.P1S4Reference
namespace Helmholtz.P1S4Local

variable {m : ℝ → Plane → ℝ} {Ψ : ℝ → Flow}

theorem radius_choice {P : ℝ → ℝ → Prop}
    (h : ∀ σ r : ℕ → ℝ, Tendsto σ atTop (𝓝[>] 0) → Tendsto r atTop (𝓝[>] 0) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ j in atTop, P (r (ψ j)) (σ (ψ j))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), P δ e := by
  by_contra! hn
  let r := fun j : ℕ => 1/((j:ℝ)+1)
  have hr (j) : 0 < r j := by unfold r; positivity
  have h₁ (j) : ∃ e, 0 < e ∧ e < r j ∧ ¬P (r j) e := by
    have h₂ : ∃ᶠ e in 𝓝[>] (0:ℝ), ¬P (r j) e := hn (r j) (hr j)
    obtain ⟨e,he,ht,hu⟩ := (h₂.and_eventually
      ((show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hr j))))).exists
    exact ⟨e,ht,hu,he⟩
  choose σ hσ using h₁
  have ht : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hr⟩
  have hu : Tendsto σ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun j => (hσ j).1.le)
      (fun j => (hσ j).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j => (hσ j).1⟩
  obtain ⟨ψ,_,hv⟩ := h σ r hu ht
  obtain ⟨j,hj⟩ := hv.exists
  exact (hσ _).2.2 hj

theorem uniform_flow (hm : Smoothing m) (hu : LimitUniqueness m)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (B : ℝ) {T l ε : ℝ} (hT : 0 ≤ T) (hl : 0 < l) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : Pair, ‖z‖ ≤ B → l ≤ ‖z.2‖ →
      ∀ w, dist w z ≤ δ → ∀ t, |t| ≤ T → dist (Ψ h t w) (Ψ h t z) ≤ ε := by
  apply radius_choice
  intro σ r hσ hr
  obtain ⟨ψ,a,Φ,hψ,_,hf⟩ := selection m hm hu Ψ hΨ σ hσ
  obtain ⟨d,hd⟩ := window hf.1 B T hl he
  obtain ⟨hd,h₁,h₂,_,h₃⟩ := hd
  obtain ⟨_,_,_,_,_,h₄⟩ := hf
  have h₅ := h₄ (B+1) T (l/2) (ε/2) hT (by positivity) (by positivity)
  have h₆ := (hr.comp hψ.tendsto_atTop).eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < 2*d by positivity)))
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [h₅,h₆] with j hnear hsmall z hz hz' w hw t ht
  have hd' : dist w z ≤ 2*d := hw.trans (show r (ψ j) < 2*d from hsmall).le
  have h₇ : ‖w‖ ≤ B+1 := by
    have h := dist_triangle w z 0
    rw [dist_zero_right,dist_zero_right] at h
    linarith
  have h₈ : l/2 ≤ ‖w.2‖ := by
    have h := dist_triangle z.2 w.2 0
    rw [dist_zero_right,dist_zero_right,dist_comm z.2] at h
    rw [Prod.dist_eq] at hd'
    linarith [(le_max_right _ _).trans hd']
  have h₉ := hnear w h₇ h₈ t ht
  have h₁₀ := hnear z (by linarith) (by linarith) t ht
  have h₁₁ := h₃ z hz w hd' t ht
  rw [dist_comm] at h₁₀
  change dist (Ψ ((σ ∘ ψ) j) t w) (Ψ ((σ ∘ ψ) j) t z) ≤ _
  exact (dist_triangle _ (Φ t w) _).trans ((add_le_add le_rfl
    (dist_triangle _ (Φ t z) _)).trans (by linarith))

#print axioms radius_choice
#print axioms uniform_flow
end Helmholtz.P1S4Local
end

/-! Lemma 4.4, C. A single enlargement in the exact original
separation predicate suffices along each scaled track of missed
rays. The enlargement is independent of the desired order. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile Helmholtz.P1Path
namespace Helmholtz.P1S4Local

variable {R D ε : ℝ} {m : ℝ → Plane → ℝ} {b : Symbol} {χ : ℝ → ℝ} {Ψ : ℝ → Flow}

def separated (m : ℝ → Plane → ℝ) (Ψ : ℝ → Flow) (b : Symbol) (χ : ℝ → ℝ)
    (p : Track R D) (κ : ℝ) :=
  separatedAt (medium m p) (rescale Ψ p) (fun _ => final κ) (fun e => initial (p e) b κ) χ κ

theorem fixed_enlargement (hm : Smoothing m) (hu : LimitUniqueness m)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hb : Pure b) (H : Profile χ) (he : 0 < ε) (hR : 0 < R) (p : Track R D) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ e in 𝓝[>] (0:ℝ),
      missed m b ε e (p e) → separated m Ψ b χ p κ e (-(p e).span) := by
  have hs := smooth hm hR p
  obtain ⟨c,_,hc,_,h₁⟩ := hs.1
  obtain ⟨l,hl,hχ⟩ := gap_energy H
  obtain ⟨B,hB,h₂⟩ := active_bound (R:=R) (D:=D) hb
  obtain ⟨δ,hδ,h₃⟩ := uniform_flow hs (unique_scaled hm hu p)
    (scaled_trajectory hm hΨ p) (B+1) (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 < Real.sqrt (l*c) by positivity) (show 0 < ε/2 by positivity)
  let κ := min (min 1 l) (min δ ε) / 10
  have hk : 0 < κ := by unfold κ; positivity
  have h₄ : 10*κ ≤ min (min 1 l) (min δ ε) := by unfold κ; linarith
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₄
  obtain ⟨h₅,h₇⟩ := le_min_iff.mp h₅
  obtain ⟨h₈,h₉⟩ := le_min_iff.mp h₆
  refine ⟨κ,hk,by linarith,?_⟩
  filter_upwards [h₁,h₃,(small_parameter p).eventually hΨ] with
    e hbound hmove ht hmiss z w hin hout henergy
  obtain ⟨ξ,hξ,hd⟩ := initial_near hk hin
  have hw := final_near hk hout
  let q : Pair := ((p e).center,ξ)
  have hq := h₂ (p e) ξ hξ
  have hz : ‖z‖ ≤ B+1 := by
    have h := dist_triangle z q 0
    rw [dist_zero_right,dist_zero_right] at h
    change dist z q ≤ 3*κ at hd
    change ‖q‖ ≤ B at hq
    linarith
  have hz' := lower_momentum hc hl hχ (fun x => (hbound.2 x).1) (by linarith : κ ≤ l) henergy
  have h₁₀ := hmove z hz hz' q (by rw [dist_comm]; exact hd.trans (by linarith))
    (-(p e).span) (by rw [abs_neg]; exact (p e).span_abs)
  have h₁₁ := rescaled_miss p hmiss ht hξ
  let f := rescale Ψ p e (-(p e).span)
  change ε ≤ ‖(f q).1‖ at h₁₁
  change dist (f q) (f z) ≤ ε/2 at h₁₀
  change κ ≤ dist (f z) w
  rw [Prod.dist_eq] at h₁₀ ⊢
  have h₁₂ := dist_triangle (f q).1 (f z).1 0
  have h₁₃ := dist_triangle (f z).1 w.1 0
  rw [dist_zero_right,dist_zero_right] at h₁₂ h₁₃
  exact le_trans (by linarith [(le_max_left _ _).trans h₁₀] :
    κ ≤ dist (f z).1 w.1) (le_max_left _ _)

#print axioms fixed_enlargement
end Helmholtz.P1S4Local
end

/-! Lemmas 4.2 and 4.4, C. Apply the finite-chain argument
to the adjoint in moving coordinates. The unknown local construction
is exactly the earlier chart condition for a single propagator.
All changes of scales in the norm-to-kernel estimate are explicit. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile Helmholtz.P1Path
open Helmholtz.P1S4Global Helmholtz.P1S4Regular
open scoped InnerProduct
namespace Helmholtz.P1S4Local

variable {m n : ℝ → Plane → ℝ} {Ψ Φ : ℝ → Flow} {b d : Symbol} {χ : ℝ → ℝ}

def Tracks (m : ℝ → Plane → ℝ) (Ψ : ℝ → Flow) (b : Symbol) (χ : ℝ → ℝ) :=
  ∀ R > (0:ℝ), ∀ D > (0:ℝ), ∀ p : Track R D, ∀ κ : ℝ, 0 < κ → κ ≤ 1 →
    Charts (medium m p) (rescale Ψ p) (fun _ => final κ) (fun e => initial (p e) b κ) χ
      (fun e t => (scaledOp m b χ p κ e (-t))†) 1 κ

theorem Tracks.gain (hm : Smoothing m) (hu : LimitUniqueness m)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hb : Pure b) (H : Profile χ) (hc : Tracks m Ψ b χ) :
    Gain m b (core m b χ) := by
  apply from_tracks hm hb H
  intro R hR D hD ε he p
  obtain ⟨κ,hκ,hκ',h₁⟩ := fixed_enlargement hm hu hΨ hb H he hR p
  have h₂ := P1S4Global.rapid (medium m p) (smooth hm hR p) (unique_scaled hm hu p)
    (rescale Ψ p) (scaled_trajectory hm hΨ p) _ _ χ _ zero_le_one hκ
    (hc R hR D hD p κ hκ hκ')
  apply decay_from_norm hm H hb p hκ
  intro j
  obtain ⟨C,hC,h₃⟩ := h₂ j
  refine ⟨C,hC,?_⟩
  filter_upwards [h₁,h₃] with e hs ht hmiss
  have h₄ := ht (-(p e).span) (by rw [abs_neg]; exact (p e).span_abs) (hs hmiss)
  simpa only [neg_neg,ContinuousLinearMap.adjoint.norm_map] using h₄

theorem short_charts (hm : Smoothing m) (hn : Smoothing n)
    (hu : LimitUniqueness m) (hv : LimitUniqueness n)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hΦ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (n h) z (fun t => Φ h t z))
    {l R c : ℝ} (hw : Cutoffs b d χ l R c) (hp : tsupport χ ⊆ Ioi 0)
    (hc : Tracks m Ψ b χ) (hd : Tracks n Φ d χ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ e f : Symbol, Pure e → Pure f →
    ∀ L : Plane → ℂ, Continuous L → HasCompactSupport L →
    ∀ ω : ℝ → ℂ, ContDiff ℝ 1 ω → HasCompactSupport ω → ω 0 = 1 →
    (∀ s, ω s ≠ 0 → |s| ≤ τ) →
    ShortGoal m n b d χ (integralOp (two m n b d e f χ ω))
      (integralOp (restricted m n b d χ L ω)) (quantization (fun y => L y^2)) := by
  have H : Profile χ := ⟨hw.χSmooth,hw.χCompact,hp⟩
  exact short_one hm hn hw hp (hc.gain hm hu hΨ ⟨hw.bSmooth,hw.bCompact⟩ H)
    (hd.gain hn hv hΦ ⟨hw.dSmooth,hw.dCompact⟩ H)

#print axioms Tracks.gain
#print axioms short_charts
end Helmholtz.P1S4Local
end
