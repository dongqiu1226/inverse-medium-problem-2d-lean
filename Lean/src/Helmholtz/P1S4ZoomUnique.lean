import Helmholtz.P1S4ZoomBack
import Helmholtz.P1S4ZoomLimit
import Helmholtz.P1S4FlatLine

/-! Lemma 4.4, C. Limit uniqueness on each rescaled track.
A collapsed scale gives an exact constant coefficient. A positive
limit scale gives a bijection on complete trajectories. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Selection
open Helmholtz.P1S4Flow Helmholtz.P1Path
namespace Helmholtz.P1S4Local

variable {R D : ℝ} {m : ℝ → Plane → ℝ} {Ψ : ℝ → Flow}

theorem unique_scaled (hm : Smoothing m) (hu : LimitUniqueness m) (p : Track R D) :
    LimitUniqueness (medium m p) := by
  intro σ a hσ ha hp hc z hz
  obtain ⟨τ,b,y,L,hb,hL,he⟩ := limit_zoom hm p (σ:=σ) (a:=a) ⟨hσ,ha,hp,hc⟩
  rw [he]
  rcases hL.eq_or_lt with he'|hp'
  · rw [← he',show zoom b y 0 = fun _ => b y by funext x; simp [zoom]]
    exact P1S4Actual.line_unique _ _
  obtain ⟨hτ,hb',hb₁,hb₂⟩ := hb
  have hd := hb'.differentiable one_ne_zero
  exact complete_zoom hd (entire hd hb₁ (hu _ _ hτ hb' hb₁ hb₂)) y hp' z

def rescale (Ψ : ℝ → Flow) (p : Track R D) (e : ℝ) : Flow :=
  fun t z => inward (p e).y (p e).L
    (Ψ ((p e).h e) ((p e).L*t) (outward (p e).y (p e).L z))

theorem scaled_trajectory (hm : Smoothing m)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z)) (p : Track R D) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ z, Trajectory (medium m p e) z (fun t => rescale Ψ p e t z) := by
  obtain ⟨_,_,_,_,h₁⟩ := hm.1
  filter_upwards [(small_parameter p).eventually h₁,(small_parameter p).eventually hΨ]
    with e hs ht z
  exact to_zoom (hs.1.differentiable (by simp)) (p e).positive (ht _)

#print axioms unique_scaled
#print axioms scaled_trajectory
end Helmholtz.P1S4Local
end
