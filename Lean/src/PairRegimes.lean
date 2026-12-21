import CloseOptical
import WFB3PerturbPairs
import RealModal
import JointAnalysis

noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Helmholtz.Data Helmholtz.Simple Set Filter MeasureTheory
open Helmholtz.Concentration.P1S5Geometry

/-- The two scales before matching to the noise threshold. The first
estimate compares responses in the Hilbert space of measured patterns.
The second compares Euclidean ray integrals to metric travel times. -/
def Regimes (F : Forward) (S : Set Helmholtz.Data.Medium) (f : Plane → ℝ)
    (B m j a C K N : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u.n = signed f N a m → v.n = signed f N (-a) m →
    ∀ k ∈ Helmholtz.Data.band K,
    (K ≤ N^((m+j+1)/2) → ∃ z : Pattern,
      ‖z‖ ≤ C*a*(k*N^(-(m+j)-1/2)) ∧
      ‖F u k - F v k - z‖ ≤ C*a^2*(k^((5:ℝ)/2)*N^(-2*m-2*j))) ∧
    (N^((m+j+1)/2) < K →
      max (twoSize u) (twoSize v) ≤ C*a*N^(2-m) ∧
      Real.sqrt (clippedEnergy (observedMeasure B) (arcDistance B) u v k) ≤
        k * (C*a*N^(-(m+j)-1/2) + C*N^(2-2*m)))

theorem pre_of_regimes {F : Forward} {S : Set Helmholtz.Data.Medium} {f : Plane → ℝ}
    {B m j a C K N : ℝ} (hc : 1 ≤ C) (ha : 0 < a) (hk : 2 ≤ K) (hn : 0 < N)
    (opt : ChordObservation B S F C) (data : Regimes F S f B m j a C K N) :
    preTolerance F S f m j a (2*C^2) K N := by
  intro u hu v hv h1 h2 k hmem
  have hkl : K/2 ≤ k := hmem.1
  have hku : k ≤ K := hmem.2
  have hp : 1 ≤ k := by linarith
  have hpos := zero_lt_one.trans_le hp
  have hK : 0 < K := by linarith
  have hC := zero_lt_one.trans_le hc
  have hcc : C ≤ 2*C^2 := by nlinarith
  obtain ⟨lo,hi⟩ := data u hu v hv h1 h2 k hmem
  constructor
  · intro h
    obtain ⟨z,hz,hr⟩ := lo h
    have htr := norm_add_le z (F u k - F v k - z)
    rw [add_comm, sub_add_cancel] at htr
    refine (htr.trans (add_le_add hz hr)).trans (add_le_add ?_ ?_)
    · gcongr
    · gcongr
  · intro h
    obtain ⟨hs,hw⟩ := hi h
    have hinv : k⁻¹ ≤ 2*K⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpos hK]
      linarith
    have hw' := hw.trans (mul_le_mul_of_nonneg_right hku (by positivity))
    refine (opt u hu v hv k hp).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hw' hs) hinv) hC.le).trans ?_)
    calc
      _ = (C^2*a)*(K*N^(-(m+j)-1/2)) + C^2*(K*N^(2-2*m)) +
          C^2*a*N^(2-m) + 2*C*K⁻¹ := by ring
      _ ≤ _ := by
        have hsq : C^2 ≤ 2*C^2 := by nlinarith
        have h2c : 2*C ≤ 2*C^2 := by nlinarith
        gcongr

def ProfileEstimates (B C : ℝ) (F : Forward) (l : ℕ) (β ε : ℝ) : Prop :=
  let m := (l:ℝ)+β
  let S := smallClass l β ε
  ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b →
    ∃ X : ℝ, ∀ᶠ K : ℝ in atTop, ∀ N : ℝ, X ≤ N → N ≤ K/8 →
      Regimes F S (oscillatory N) B m 0 a C K N ∧
      Regimes F S (localized N) B m 1 a C K N

theorem perturb_data {l : ℕ} {B C β ε : ℝ} {F : Forward}
    (hc : 1 ≤ C) (opt : ChordObservation B (smallClass l β ε) F C)
    (data : ProfileEstimates B C F l β ε) : PerturbData F l β ε := by
  obtain ⟨b,hb,H⟩ := data
  refine ⟨2*C^2,b,by positivity,hb,?_⟩
  intro a ha hab
  obtain ⟨X,hX⟩ := H a ha hab
  refine ⟨max 1 X,?_⟩
  filter_upwards [hX,eventually_ge_atTop (2:ℝ)] with K h hk
  intro N hn hN
  obtain ⟨hp,hx⟩ := max_le_iff.mp hn
  obtain ⟨h0,h1⟩ := h N hx hN
  exact ⟨pre_of_regimes hc ha hk (zero_lt_one.trans_le hp) opt h0,
    pre_of_regimes hc ha hk (zero_lt_one.trans_le hp) opt h1⟩
end Helmholtz.P1S5Flow.Perturb
end
