import BoundaryPhase
import PhaseL2

/- The admissible frequency window is part of this estimate. It comes
from the quadratic error alone. A larger window, or any claim uniform
over unbounded frequencies for fixed N, requires a further argument. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart

open Virial BTwo
open scoped ENNReal

theorem window_error {N m k : ℝ} (hn : 1 ≤ N)
    (hk : |k| ≤ N^(2*m-3)) (J b : ℝ) :
    |k| * (2*J^2*b^2/N^(2*m-2)) ≤ 2*J^2*b^2/N := by
  have hp := zero_lt_one.trans_le hn
  have he : N^(2*m-2) = N^(2*m-3)*N := by
    rw [show 2*m-2 = (2*m-3)+1 by ring,Real.rpow_add hp,Real.rpow_one]
  apply (mul_le_mul_of_nonneg_right hk (by positivity :
    0 ≤ 2*J^2*b^2/N^(2*m-2))).trans
  rw [he]
  have hu := (Real.rpow_pos_of_pos hp (2*m-3)).ne'
  have hv := hp.ne'
  exact le_of_eq (by field_simp)

theorem phase_window {N m C k J b a : ℝ} {f : Plane → ℝ} {E : Set (ℝ × ℝ)}
    (hn : 1 ≤ N) (hc : 0 < C) (hE : MeasurableSet E)
    (hv : volume E ≤ ENNReal.ofReal (C/N^2))
    (ht : ∀ uv : ℝ × ℝ, canonical (1/3) uv → uv ∉ E →
        let z := circlePoint (1/3) uv.1
        let w := circlePoint (1/3) uv.2
        |transit f a z w - transit f (-a) z w| ≤ 2*J^2*b^2/N^(2*m-2))
    (hk : |k| ≤ N^(2*m-3)) :
    phaseEnergy f a k ≤
      ENNReal.ofReal ((4*C + (2*J^2*b^2)^2*(2*Real.pi/3)^2)/N^2) := by
  have hp := zero_lt_one.trans_le hn
  have he (uv : ℝ × ℝ) (hu : uv ∈ arcSquare) (ho : uv ∉ E) :
      ‖phaseGap f a k uv‖ ≤ 2*J^2*b^2/N :=
    (phase_bound (ht uv hu ho)).trans (window_error hn hk J b)
  apply (square_exception hE hv (by positivity) (phase_diameter f a k) he).trans
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem concentrated_geometry {q : Plane → ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hq : ContDiff ℝ r q) (hk : HasCompactSupport q) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℝ, 1 ≤ N → tsupport (profile q N 1) ⊆ K →
      ∀ m : ℝ, 2 ≤ m → ∀ b : ℝ, |b| ≤ B →
        let n := medium (profile q N 1) (amplitude N m b)
        Coefficient n 2 ∧ (∀ z, 1/2 ≤ n z ∧ n z ≤ 2) ∧
          allLaunches n ∧ escapes n ∧ hitUnique n ∧ opticalMinimum n ∧
          Continuous (circularDistance n) := by
  obtain ⟨J,hJ,h⟩ := power_profile_jets hq hk
  refine ⟨(1/2000)/J,by positivity,?_⟩
  intro N hN hs m hm b hb
  let a := amplitude N m b
  have hp : ContDiff ℝ 2 (profile q N a) :=
    (profile_reg hq N a).of_le (by exact_mod_cast hr)
  have hk' : tsupport (profile q N a) ⊆ K := by
    apply Set.Subset.trans _ hs
    apply closure_mono
    intro z hz
    change profile q N a z ≠ 0 at hz
    change profile q N 1 z ≠ 0
    simp only [profile,one_mul] at hz ⊢
    exact fun hh => hz (by rw [hh,mul_zero])
  have hj (i : ℕ) (hi : i ≤ 2) (z : Plane) :
      ‖iteratedFDeriv ℝ i (profile q N a) z‖ ≤ 1/2000 := by
    have hi' : (i:ℝ) ≤ 2 := by exact_mod_cast hi
    have hs' : N^((i:ℝ)-m) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        hN (show (i:ℝ)-m ≤ 0 by linarith)
    exact (h N hN m b i (hi.trans hr) z).trans
      ((mul_le_of_le_one_right (by positivity) hs').trans ((le_div_iff₀ hJ).mp hb))
  have hv : medium (profile q N 1) (amplitude N m b) =
      fun z => 1+profile q N a z := by funext z; simp [medium,profile,a]
  rw [hv]
  obtain ⟨hc,hl,ha,he,hu,ho⟩ := small_optics hp hk' hj
  exact ⟨hc,hl,ha,he,hu,ho,circular_continuous hp hk' hj⟩

theorem joint_window {c : ℝ} {r D : ℕ} (hc : 0 < c) (hc' : c < 1/32)
    (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ) (J C B N₀ E : ℝ),
      AreaWitness c r D q G ∧ 0 < J ∧ 0 < C ∧ 0 < B ∧ 1 ≤ N₀ ∧
      0 < E ∧ E = (∫ z : Plane, (q z)^2) ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ m : ℝ, 2 ≤ m → ∀ b : ℝ, |b| ≤ B →
        let f := profile q N 1
        let a := amplitude N m b
        let n := medium f a
        let n' := medium f (-a)
        tsupport f ⊆ K ∧ f ≠ 0 ∧
        Coefficient n 2 ∧ Coefficient n' 2 ∧
        allLaunches n ∧ allLaunches n' ∧ escapes n ∧ escapes n' ∧
        hitUnique n ∧ hitUnique n' ∧ opticalMinimum n ∧ opticalMinimum n' ∧
        (∫ z : Plane, (n z-n' z)^2) = (4*b^2/N^(2*m+1))*E ∧
        (∀ i : ℕ, i ≤ r → ∀ z : Plane,
          ‖iteratedFDeriv ℝ i (profile q N a) z‖ ≤ |b| * J*N^((i:ℝ)-m)) ∧
        ∀ k : ℝ, |k| ≤ N^(2*m-3) →
          Continuous (phaseGap f a k) ∧
          IntegrableOn (fun uv => ‖phaseGap f a k uv‖^2) arcSquare ∧
          realPhaseEnergy f a k ≤ (4*C+(2*J^2*b^2)^2*(2*Real.pi/3)^2)/N^2 ∧
          phaseEnergy f a k ≤
            ENNReal.ofReal ((4*C+(2*J^2*b^2)^2*(2*Real.pi/3)^2)/N^2) := by
  obtain ⟨q,G,J,C,A,N₀,E,hw,hJ,hC,hA,hN,hE,he,h⟩ := paired_profiles hc hc' hr hD
  obtain ⟨B,hB,hg⟩ := concentrated_geometry (by omega : 2 ≤ r) hw.2.1 hw.2.2.1
  refine ⟨q,G,J,C,min A B,N₀,E,hw,hJ,hC,lt_min hA hB,hN,hE,he,?_⟩
  intro N hN' m hm b hb
  have hn := hN.trans hN'
  obtain ⟨h₀,h₁,_,hs,hne,hp⟩ := h N hN'
  obtain ⟨ha,hb'⟩ := le_min_iff.mp hb
  obtain ⟨_,hx,hy,hL,hd,ht⟩ := hp m (by linarith) b ha
  obtain ⟨h₂,_,h₃,_,h₄,hm₁,hc₁⟩ := hg N hn hs m hm b hb'
  have hn' := hg N hn hs m hm (-b) (by rwa [abs_neg])
  have hi : amplitude N m (-b) = -amplitude N m b := by simp [amplitude, neg_div]
  rw [hi] at hn'
  obtain ⟨h₅,_,h₆,_,h₇,hm₂,hc₂⟩ := hn'
  refine ⟨hs,hne,h₂,h₅,h₃,h₆,hx,hy,h₄,h₇,hm₁,hm₂,hL,hd,?_⟩
  intro k hk
  have hph := phase_regular hc₁ hc₂ k
  have hbnd := phase_window hn hC h₀ h₁ (fun uv hu ho => (ht uv hu ho).2) hk
  exact ⟨hph,(measured_phase hph).1,phase_to_real hph (by positivity) hbnd,hbnd⟩

#print axioms window_error
#print axioms phase_window
#print axioms concentrated_geometry
#print axioms joint_window
end Helmholtz.Concentration.Lines.Endpoint
end
