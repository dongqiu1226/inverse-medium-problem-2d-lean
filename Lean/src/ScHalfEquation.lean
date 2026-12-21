import ScPhysicalKernel

/-!
Lemma 4.3, lines 919–927. Integration by parts on the actual
positive band of the self-adjoint graph. Endpoints may be
positive or negative. Oriented integration accounts for both
signs without requiring an evenness identity for ω'.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


theorem oriented_comm (A : Op) {f : ℝ → Signal} {a b : ℝ}
    (hi : IntervalIntegrable f volume a b) :
    A (∫ t in a..b, f t) = ∫ t in a..b, A (f t) := by
  rcases le_total a b with h | h
  · rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
      A.integral_comp_comm hi.1]
  · rw [intervalIntegral.integral_of_ge h,intervalIntegral.integral_of_ge h,
      map_neg,A.integral_comp_comm hi.2]

def cutWave (U : ℝ → Op) (h E : ℝ) («ω» : ℝ → ℝ) (f : Signal) (t : ℝ) :=
  («ω» t : ℂ) • wave U 1 h E 0 f t

def cutDrive (U : ℝ → Op) (h E : ℝ) («ω» : ℝ → ℝ) (f : Signal) (t : ℝ) :=
  («ω» t : ℂ) • drive U 1 h E 0 f t

def halfResolvent (U : ℝ → Op) (h E T : ℝ) («ω» : ℝ → ℝ) (f : Signal) :=
  ∫ t in (0:ℝ)..T, cutDrive U h E «ω» f t

def cutoffSource (U : ℝ → Op) (h E T : ℝ) («ω» : ℝ → ℝ) (f : Signal) :=
  ∫ t in (0:ℝ)..T, cutWave U h E (deriv «ω») f t

def shifted (Q : Op) (E : ℝ) := Q - (E:ℂ) • identityOp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {p : Ω → ℝ} {Λ h E T : ℝ}
variable {P Q : Op} {U : ℝ → Op} {«ω» : ℝ → ℝ} {f : Signal}

theorem shifted_at (Q : Op) (E : ℝ) (x : Signal) : shifted Q E x = Q x - (E:ℂ) • x := rfl

theorem on_band_fixed (hp : Mult Φ (energyMask p Λ) P)
    (hf : InBand Φ p Λ f) : P f = f := by
  apply Φ.injective
  apply Lp.ext
  filter_upwards [hp f,hf] with ξ he hb
  rw [he,energyMask]
  by_cases h : |p ξ| ≤ Λ
  · simp [h]
  · simp [h,hb (lt_of_not_ge h)]

theorem undamped_derivative
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ p Λ f) (E t : ℝ) :
    HasDerivAt (wave U 1 h E 0 f) (-(shifted Q E (drive U 1 h E 0 f t))) t := by
  obtain ⟨_,he,hd⟩ := band_evolves ev clip hΛ hf t
  rw [he] at hd
  have heq : pole 1 E 0 = (E:ℂ) := by simp [pole]
  have hg := (damp_derivative 1 h E 0 t).smul hd
  unfold wave
  convert hg using 1 <;> try rfl
  rw [shifted_at,heq]
  unfold drive wave
  simp only [map_smul,smul_smul]
  module

theorem cut_derivative
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ p Λ f) (hw : ContDiff ℝ 1 «ω») (E t : ℝ) :
    HasDerivAt (cutWave U h E «ω» f)
      (cutWave U h E (deriv «ω») f t - shifted Q E (cutDrive U h E «ω» f t)) t := by
  have ho : HasDerivAt (fun s ↦ («ω» s : ℂ)) (Complex.ofRealCLM (deriv «ω» t)) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((hw.differentiable one_ne_zero) t).hasDerivAt
  have hd := ho.smul (undamped_derivative ev clip hΛ hf E t)
  unfold cutWave cutDrive
  rw [map_smul, sub_eq_add_neg, ← smul_neg, add_comm]
  exact hd


theorem cut_continuous
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ p Λ f) (hw : ContDiff ℝ 1 «ω») (E : ℝ) :
    Continuous (cutDrive U h E «ω» f) ∧ Continuous (cutWave U h E (deriv «ω») f) := by
  have hc := Complex.continuous_ofReal.comp hw.continuous
  have hd := Complex.continuous_ofReal.comp (hw.continuous_deriv le_rfl)
  exact ⟨hc.smul (drive_continuous ev clip hΛ hf E 0),
    hd.smul (continuous_iff_continuousAt.mpr
      (fun t ↦ (undamped_derivative ev clip hΛ hf E t).continuousAt))⟩

theorem truncated_equation
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ p Λ f) (hw : ContDiff ℝ 1 «ω»)
    (h0 : «ω» 0 = 1) (ht : «ω» T = 0) (E : ℝ) :
    shifted Q E (halfResolvent U h E T «ω» f) = f + cutoffSource U h E T «ω» f := by
  obtain ⟨hc,hs⟩ := cut_continuous ev clip hΛ hf hw E
  have hj : Continuous (fun t => shifted Q E (cutDrive U h E «ω» f t)) := (shifted Q E).continuous.comp hc
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := T) (fun t _ ↦ cut_derivative ev clip hΛ hf hw E t)
    ((hs.sub hj).intervalIntegrable 0 T)
  have hu : cutWave U h E «ω» f 0 = f := by
    simp [cutWave,wave,h0,damp,evolution_at_zero ev]
  have hv : cutWave U h E «ω» f T = 0 := by simp [cutWave,ht]
  rw [hu,hv,intervalIntegral.integral_sub (hs.intervalIntegrable _ _)
    (hj.intervalIntegrable _ _)] at hd
  rw [halfResolvent,oriented_comm _ (hc.intervalIntegrable _ _),cutoffSource]
  change (∫ t in (0:ℝ)..T, cutWave U h E (deriv «ω») f t) -
    (∫ t in (0:ℝ)..T, shifted Q E (cutDrive U h E «ω» f t)) = 0 - f at hd
  rw [sub_eq_iff_eq_add] at hd
  rw [hd]
  abel

theorem truncated_graph {G : Graph} (rep : ∀ x y, G x y ↔ spectralGraph Φ p x y)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (hp : Mult Φ (energyMask p Λ) P)
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ p Λ f) (hw : ContDiff ℝ 1 «ω»)
    (h0 : «ω» 0 = 1) (ht : «ω» T = 0) (E : ℝ) :
    G (halfResolvent U h E T «ω» f)
      (f + cutoffSource U h E T «ω» f + (E:ℂ) • halfResolvent U h E T «ω» f) := by
  have hj : P (halfResolvent U h E T «ω» f) = halfResolvent U h E T «ω» f := by
    have hc := (cut_continuous ev clip hΛ hf hw E).1
    rw [halfResolvent,oriented_comm _ (hc.intervalIntegrable _ _)]
    have he (t : ℝ) : P (cutDrive U h E «ω» f t) = cutDrive U h E «ω» f t := by
      unfold cutDrive drive wave
      simp only [map_smul,on_band_fixed hp (evolution_preserves_band ev hf t)]
    simp_rw [he]
  have hg := cut_graph hp clip (halfResolvent U h E T «ω» f)
  have he := truncated_equation ev clip hΛ hf hw h0 ht E
  rw [shifted_at,sub_eq_iff_eq_add] at he
  rw [hj,he] at hg
  exact (rep _ _).mpr hg

theorem truncated_physical {n : ScalarField} (w : Weights n) (hn : ∀ x, 0 < n x)
    (rep : ∀ x y, operator w h x y ↔ spectralGraph Φ p x y)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (hp : Mult Φ (energyMask p Λ) P)
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ p Λ f) (hw : ContDiff ℝ 1 «ω»)
    (h0 : «ω» 0 = 1) (ht : «ω» T = 0) (E : ℝ) :
    stationary n h (E:ℂ) (w.B (halfResolvent U h E T «ω» f))
      (w.T (f + cutoffSource U h E T «ω» f)) := by
  rw [stationary_iff w hn,root_inverse w hn,inverse_root w hn]
  exact truncated_graph rep ev hp clip hΛ hf hw h0 ht E

#print axioms oriented_comm
#print axioms shifted_at
#print axioms on_band_fixed
#print axioms undamped_derivative
#print axioms cut_derivative
#print axioms cut_continuous
#print axioms truncated_equation
#print axioms truncated_graph
#print axioms truncated_physical

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
