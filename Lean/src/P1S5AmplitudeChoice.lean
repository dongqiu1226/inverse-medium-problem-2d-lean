import P1S5Prepared
import Helmholtz.P1S5CutRate

/-!
Class C. Lemma 5.9, source/main.tex 3118–3129.
Choose the amplitude using the fixed profile only. Once it is fixed,
the threshold for the scale may depend on both remainder constants.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration Helmholtz.P1Stretch Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
set_option maxHeartbeats 1300000


variable {P : Plane → ℝ} {m κ h A : ℝ} {N J : ℕ} {μ : ℝ → MetricJet}

theorem amplitude_choice {r : ℕ} (hp : ContDiff ℝ r P) (hk : HasCompactSupport P)
    (hr : N ≤ r) (ha : 0 < A) (m : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℝ, |s| ≤ κ → ∀ h ∈ Ioc 0 1,
      scaled (cutTerm (profileOne P s m h)) N (A/2) h m := by
  obtain ⟨R,hR,hb⟩ := (profileOne_rate hp hk hr 1 m 1).cut
  refine ⟨(A/2)/(R+1),by positivity,?_⟩
  intro s hs h hh
  have he : cutTerm (profileOne P s m h) =
      fun z => s*cutTerm (fun y => (1:ℝ)*profileOne P 1 m h y) z := by
    funext z
    simp only [cutTerm,profileOne]
    ring
  rw [he]
  apply ((hb h hh).times s).mono hh.1
  linarith [(le_div_iff₀ (by positivity : 0 < R+1)).mp hs,abs_nonneg s]

theorem Rate.small_cut {f : RealField}
    (hf : Rate N (2*m-4) f) (hm : 5 ≤ m) (ha : 0 < A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ h ∈ Ioo 0 ρ, scaled (cutTerm (f h)) N (A/2) h m := by
  obtain ⟨R,hR,hb⟩ := hf.cut
  refine ⟨min 1 ((A/2)/(R+1)),by positivity,min_le_left _ _,?_⟩
  intro h hh
  obtain ⟨hh₁,hh₂⟩ := lt_min_iff.mp hh.2
  apply ((hb h ⟨hh.1,hh₁.le⟩).changeOrder hh.1 m).mono hh.1
  have hv : h^(2*m-4-m) ≤ h :=
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh₁.le (show (1:ℝ) ≤ 2*m-4-m by linarith)).trans_eq
      (Real.rpow_one _)
  refine (mul_le_mul_of_nonneg_left hv hR).trans ?_
  linarith [(lt_div_iff₀ (by positivity : 0 < R+1)).mp hh₂,hh.1]

theorem corrected_scale (hp : scaled (cutTerm (profileOne P κ m h)) N (A/2) h m)
    (hr : scaled (cutTerm (remainder μ J h)) N (A/2) h m) (hh : 0 < h) :
    scaled (fun z => corrected P m κ h (J-1) (μ h) z - 1) N A h m ∧
      tsupport (fun z => corrected P m κ h (J-1) (μ h) z - 1) ⊆ closedBall 0 (1/2) := by
  have he : (fun z => corrected P m κ h (J-1) (μ h) z - 1) =
      cutTerm (profileOne P κ m h) + cutTerm (remainder μ J h) := by
    funext z
    simp only [corrected,cutTerm,profileOne,stretch,remainder,Pi.add_apply]
    ring
  refine ⟨?_,?_⟩
  · rw [he]
    exact (hp.plus hr).mono hh (by linarith)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra! hg
  exact hz (by simp [corrected,cut_zero hg.le])

#print axioms amplitude_choice
#print axioms Rate.small_cut
#print axioms corrected_scale
end Helmholtz.P1S5Flow
end
