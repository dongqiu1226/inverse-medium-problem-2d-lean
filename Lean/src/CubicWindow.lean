import ConcentratedWindow
import CubicTransit

/- Section 5.9. Same sample in the cap estimates, the ordinary disk
distance, and the L² phase norm. This is a finite frequency window for
the phases. It does not estimate the physical Green amplitudes. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart

open Virial BTwo
open scoped ENNReal

theorem cubic_cost {N m k d : ℝ} (hn : 1 ≤ N) (hd : 0 ≤ d)
    (hk : |k| ≤ N^(3*m-5)) :
    |k| *(d/N^(3*m-4)) ≤ d/N := by
  have hp := zero_lt_one.trans_le hn
  have he : N^(3*m-4) = N^(3*m-5)*N := by
    rw [show 3*m-4 = (3*m-5)+1 by ring,Real.rpow_add hp,Real.rpow_one]
  apply (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ d/N^(3*m-4))).trans
  rw [he]
  have hu := (Real.rpow_pos_of_pos hp (3*m-5)).ne'
  have hv := hp.ne'
  exact le_of_eq (by field_simp)

theorem cubic_phase {N m C k d a : ℝ} {f : Plane → ℝ} {E : Set (ℝ × ℝ)}
    (hn : 1 ≤ N) (hc : 0 < C) (hd : 0 ≤ d)
    (hE : MeasurableSet E) (hv : volume E ≤ ENNReal.ofReal (C/N^2))
    (ht : ∀ uv : ℝ × ℝ, canonical (1/3) uv → uv ∉ E →
        let z := circlePoint (1/3) uv.1
        let w := circlePoint (1/3) uv.2
        |transit f a z w - transit f (-a) z w| ≤ d/N^(3*m-4))
    (hk : |k| ≤ N^(3*m-5)) :
    phaseEnergy f a k ≤ ENNReal.ofReal ((4*C + d^2*(2*Real.pi/3)^2)/N^2) := by
  have hp := zero_lt_one.trans_le hn
  have he (uv : ℝ × ℝ) (hu : uv ∈ arcSquare) (ho : uv ∉ E) :
      ‖phaseGap f a k uv‖ ≤ d/N :=
    (phase_bound (uv := uv) (ht uv hu ho)).trans (cubic_cost hn hd hk)
  apply (square_exception hE hv (by positivity) (phase_diameter f a k) he).trans
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem cubic_window {c : ℝ} {r D : ℕ} (hc : 0 < c) (hc' : c < 1/32)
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
          ‖iteratedFDeriv ℝ i (profile q N a) z‖ ≤ |b| *J*N^((i:ℝ)-m)) ∧
        (let S := boundaryException (1/3) (profileException q N)
         MeasurableSet S ∧ volume S ≤ ENNReal.ofReal (C/N^2) ∧
           ∀ uv : ℝ × ℝ, canonical (1/3) uv → uv ∉ S →
             let z := circlePoint (1/3) uv.1
             let w := circlePoint (1/3) uv.2
             firstVariation f z w = 0 ∧
             |transit f a z w - transit f (-a) z w| ≤ 3872*(|b| *J)^3/N^(3*m-4)) ∧
        ∀ k : ℝ, |k| ≤ N^(3*m-5) →
          Continuous (phaseGap f a k) ∧
          IntegrableOn (fun uv => ‖phaseGap f a k uv‖^2) arcSquare ∧
          realPhaseEnergy f a k ≤ (4*C+(3872*(|b| *J)^3)^2*(2*Real.pi/3)^2)/N^2 ∧
          phaseEnergy f a k ≤
            ENNReal.ofReal ((4*C+(3872*(|b| *J)^3)^2*(2*Real.pi/3)^2)/N^2) := by
  obtain ⟨q,G,J,C,A,N₀,E,hw,hJ,hC,hA,hN,hE,he,h⟩ := paired_profiles hc hc' hr hD
  have hr' : 2 ≤ r := by omega
  obtain ⟨B,hB,hg⟩ := concentrated_geometry hr' hw.2.1 hw.2.2.1
  refine ⟨q,G,J,C,min A (min B ((1/2000)/J)),N₀,E,hw,hJ,hC,
    lt_min hA (lt_min hB (by positivity)),hN,hE,he,?_⟩
  intro N hN' m hm b hb
  have hn := hN.trans hN'
  obtain ⟨h₀,h₁,_,hs,hne,hp⟩ := h N hN'
  obtain ⟨ha,hb'⟩ := le_min_iff.mp hb
  obtain ⟨hu,hδ⟩ := le_min_iff.mp hb'
  obtain ⟨_,hx,hy,hL,hd,ht⟩ := hp m (by linarith) b ha
  obtain ⟨_,_,_,_,hd',_⟩ := hp m (by linarith) (-b) (by rwa [abs_neg])
  obtain ⟨h₂,_,h₃,_,h₄,hm₁,hc₁⟩ := hg N hn hs m hm b hu
  have hn' := hg N hn hs m hm (-b) (by rwa [abs_neg])
  have hi : amplitude N m (-b) = -amplitude N m b := by simp [amplitude, neg_div]
  rw [hi] at hn'
  obtain ⟨h₅,_,h₆,_,h₇,hm₂,hc₂⟩ := hn'
  let S := boundaryException (1/3) (profileException q N)
  let f := profile q N 1
  let a := amplitude N m b
  have hgap (uv : ℝ × ℝ) (hc' : canonical (1/3) uv) (ho : uv ∉ S) :
      let z := circlePoint (1/3) uv.1
      let w := circlePoint (1/3) uv.2
      |transit f a z w - transit f (-a) z w| ≤ 3872*(|b| *J)^3/N^(3*m-4) :=
    cubic_profile hr' hw.2.1 hn hJ hm hδ hs hd hd'
      (endpoints_in_disk _) (endpoints_in_disk _) (ht uv hc' ho).1
  refine ⟨hs,hne,h₂,h₅,h₃,h₆,hx,hy,h₄,h₇,hm₁,hm₂,hL,hd,
    ⟨h₀,h₁,fun uv hu ho => ⟨(ht uv hu ho).1,hgap uv hu ho⟩⟩,?_⟩
  intro k hk
  have hph := phase_regular hc₁ hc₂ k
  have hbnd := cubic_phase (m := m) (d := 3872*(|b| *J)^3) hn hC
    (by positivity) h₀ h₁ hgap hk
  exact ⟨hph,(measured_phase hph).1,phase_to_real hph (by positivity) hbnd,hbnd⟩

#print axioms cubic_cost
#print axioms cubic_phase
#print axioms cubic_window
end Helmholtz.Concentration.Lines.Endpoint
end
