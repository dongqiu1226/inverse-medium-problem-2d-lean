import Helmholtz.P1S5Move

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
The positive Fourier multipliers used to test the normal equation
are exactly finite differences of compactly supported real functions.
A common radius works at both stages of the regularity argument.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1100000

def center (j : Fin 2) (t : ℝ) (v : Contrast) := inc j (-t) (inc j t v)

variable {r : ℝ} {v : Contrast} {u : State} (j : Fin 2) (t : ℝ)

theorem Inside.center (hv : Inside r v) : Inside (r+2 * |t|) (center j t v) := by
  rw [show r+2 * |t| = r + |t| + |-t| by rw [abs_neg]; ring]
  exact (hv.inc j t).inc j (-t)

theorem center_freq (hv : Inside r v) :
    ∀ᵐ ξ ∂volume, freq (center j t v) ξ = mult 0 j t ξ • freq v ξ := by
  filter_upwards [freq_inc j (-t) (hv.inc j t),freq_inc j t hv] with ξ h₁ h₂
  rw [center,h₁,h₂,← mul_assoc,phase_pair,Complex.real_smul]

theorem Spectral.center (hu : Spectral v u) (hv : Inside r v) :
    Spectral (center j t v) (probe 0 j t u) := by
  filter_upwards [hu,probe_ae 0 j t u,center_freq j t hv] with ξ h₁ h₂ h₃
  rw [h₂,h₁,h₃,smul_comm]

theorem probe_twice (u : State) : probe 0 j t (probe 0 j t u) = probe 2 j t u := by
  apply Lp.ext
  filter_upwards [probe_ae 0 j t (probe 0 j t u),probe_ae 0 j t u,probe_ae 2 j t u]
    with ξ h₁ h₂ h₃
  rw [h₁,h₂,h₃,smul_smul]
  congr 1
  unfold mult
  rw [← pow_add]

def small (r : ℝ) := (r-1)/4

theorem small_pos (hr : 1 < r) : 0 < small r := by unfold small; linarith

theorem probe_realized (hv : Supported v) (hu : Spectral v u) (ht : |t| ≤ small r)
    {n : ℕ} (hn : n = 0 ∨ n = 2) :
    ∃ w : Contrast, Inside r w ∧ Spectral w (probe n j t u) := by
  have hv' : Inside 1 v := hv
  have hc := hv'.center j t
  unfold small at ht
  rcases hn with rfl|rfl
  · exact ⟨_,hc.mono (by linarith [abs_nonneg t]),hu.center j t hv'⟩
  rw [← probe_twice]
  exact ⟨_,(hc.center j t).mono (by linarith),(hu.center j t hv').center j t hc⟩

theorem localized_gain {k : ℕ} (hk : k = 0 ∨ k = 2) (hr : 1 < r)
    {v : ℕ → Contrast} {u : ℕ → State} {U F H : State} (hv : ∀ i, Supported (v i))
    (hu : ∀ i, Spectral (v i) (u i)) (ht : Tendsto u atTop (𝓝 U))
    (hf : Integrable (power (k+2) F)) (hh : Raised F H)
    (h : ∀ (w : Contrast) (W : State), Inside r w → Spectral w W → inner ℝ U W = inner ℝ F (freq w)) :
    Integrable (power (k+1) U) := by
  apply tested_gain hf hh (small_pos hr)
  intro j t hsmall
  have he : Continuous (fun y => inner ℝ (U-H) (probe k j t y)) :=
    continuous_const.inner (probe_cont _ _ _)
  apply tendsto_nhds_unique ((he.tendsto U).comp ht)
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr
  intro i
  obtain ⟨w,hw,hs⟩ := probe_realized j t (hv i) (hu i) hsmall hk
  change 0 = inner ℝ (U-H) (probe k j t (u i))
  rw [inner_sub_left,h _ _ hw hs,hh.pair hs,sub_self]

#print axioms Inside.center
#print axioms center_freq
#print axioms Spectral.center
#print axioms probe_twice
#print axioms small_pos
#print axioms probe_realized
#print axioms localized_gain
end Helmholtz.P1S5Gain
end
