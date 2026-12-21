import FlatBoundaryGap

/- Lemma 5.9. The singular square weight 1/|x-y| near the diagonal
is now harmless for the difference of the two phase factors.
This does not replace the distinct amplitude comparison. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart

open Virial BTwo

def chordEnergyDensity (f : Plane → ℝ) (a k : ℝ) (uv : ℝ × ℝ) : ℝ :=
  ‖phaseGap f a k uv‖^2 / chordSize uv

theorem chord_domination {f : Plane → ℝ} {a k : ℝ}
    (hz : ∀ uv : ℝ × ℝ, chordSize uv ≤ 1/8 → phaseGap f a k uv = 0)
    (uv : ℝ × ℝ) :
    0 ≤ chordEnergyDensity f a k uv ∧
      chordEnergyDensity f a k uv ≤ 8*‖phaseGap f a k uv‖^2 := by
  have hp : 0 ≤ chordSize uv := norm_nonneg _
  unfold chordEnergyDensity
  refine ⟨by positivity,?_⟩
  rcases le_or_gt (chordSize uv) (1/8) with hs|hs
  · simp [hz uv hs]
  rw [div_le_iff₀ (by linarith : 0 < chordSize uv)]
  linarith [mul_le_mul_of_nonneg_right hs.le (sq_nonneg ‖phaseGap f a k uv‖)]

theorem weighted_phase_bound {f : Plane → ℝ} {a k : ℝ}
    (hz : ∀ uv : ℝ × ℝ, chordSize uv ≤ 1/8 → phaseGap f a k uv = 0)
    (hf : Continuous (phaseGap f a k)) :
    IntegrableOn (chordEnergyDensity f a k) arcSquare ∧
      (∫ uv in arcSquare, chordEnergyDensity f a k uv) ≤ 8*realPhaseEnergy f a k := by
  have hm : Measurable (chordEnergyDensity f a k) :=
    (hf.norm.pow 2).measurable.div chordSize_continuous.measurable
  have hF : Integrable (fun uv => 8*‖phaseGap f a k uv‖^2) (volume.restrict arcSquare) :=
    (show Integrable (fun uv => ‖phaseGap f a k uv‖^2) (volume.restrict arcSquare)
      from (measured_phase hf).1).const_mul (8:ℝ)
  have hi : Integrable (chordEnergyDensity f a k) (volume.restrict arcSquare) := by
    apply hF.mono' hm.aestronglyMeasurable
    refine Eventually.of_forall fun uv => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (chord_domination hz uv).1]
    exact (chord_domination hz uv).2
  refine ⟨hi,?_⟩
  have he := integral_mono hi hF (fun uv => (chord_domination hz uv).2)
  rw [integral_const_mul] at he
  exact he

theorem weighted_cubic_window {c : ℝ} {r D : ℕ} (hc : 0 < c) (hc' : c < 1/32)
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
          (∀ uv : ℝ × ℝ, chordSize uv ≤ 1/8 → circularDistance n uv = circularDistance n' uv) ∧
          ∀ k : ℝ, |k| ≤ N^(3*m-5) →
            let U := (4*C+(3872*(|b| * J)^3)^2*(2*Real.pi/3)^2)/N^2
            Continuous (phaseGap f a k) ∧ realPhaseEnergy f a k ≤ U ∧
            IntegrableOn (chordEnergyDensity f a k) arcSquare ∧
            (∫ uv in arcSquare, chordEnergyDensity f a k uv) ≤ 8*U := by
  obtain ⟨q,G,J,C,A,N₀,E,hw,hJ,hC,hA,hN,hE,he,h⟩ := cubic_window hc hc' hr hD
  obtain ⟨B,T,hB,ht,ho⟩ := short_profile_threshold hc hc' (by omega : 2 ≤ r) hw
  refine ⟨q,G,J,C,min A B,max N₀ T,E,hw,hJ,hC,lt_min hA hB,hN.trans (le_max_left _ _),
    hE,he,?_⟩
  intro N hN' m hm b hb
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hN'
  obtain ⟨ha,hb'⟩ := le_min_iff.mp hb
  have hh := ho N h₁ m hm b hb'
  obtain ⟨hs,hn,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,hL,hj,_,hk⟩ := h N h₀ m hm b ha
  refine ⟨hs,hn,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,hL,hj,fun uv hu => (hh uv hu).1,?_⟩
  intro k hwin
  obtain ⟨hp,_,hbnd,_⟩ := hk k hwin
  obtain ⟨hi,hwt⟩ := weighted_phase_bound (fun uv hu => (hh uv hu).2 k) hp
  exact ⟨hp,hbnd,hi,hwt.trans (mul_le_mul_of_nonneg_left hbnd (by norm_num))⟩

#print axioms chord_domination
#print axioms weighted_phase_bound
#print axioms weighted_cubic_window
end Helmholtz.Concentration.Lines.Endpoint
end
