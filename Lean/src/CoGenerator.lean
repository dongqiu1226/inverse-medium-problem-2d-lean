import CoGeneratorWeights

/- Lemma 5.9, equations phasegenerator and smallchords.
A vertical line is treated by the zero extension, not by division. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair

def slopePair (h θ p : ℝ) : Plane :=
  !₂[Real.tan θ/h,p/(h*Real.cos θ)]

def generator (G : Plane → ℂ) (κ h m θ p : ℝ) : ℂ :=
  if Real.cos θ = 0 then 0 else
    Complex.I * ((κ*h^m/Real.cos θ:ℝ):ℂ) * G (slopePair h θ p)

def starGen (a : ℝ → ℝ → ℂ) (θ p : ℝ) := conj (a θ p)
def leadingGen (a : ℝ → ℝ → ℂ) (θ p : ℝ) := (a θ p-starGen a θ p)/2

theorem reverse_intercept (z : Plane) (θ : ℝ) :
    intercept z (θ+Real.pi) = -intercept z θ := by
  rw [intercept,intercept,Real.cos_add_pi,Real.sin_add_pi]
  ring

theorem reverse_pair (h θ p : ℝ) :
    slopePair h (θ+Real.pi) (-p) = slopePair h θ p := by
  simp [slopePair,Real.tan_add_pi,Real.cos_add_pi]

theorem reverse_generator (G : Plane → ℂ) (κ h m θ p : ℝ) :
    generator G κ h m (θ+Real.pi) (-p) = -generator G κ h m θ p := by
  by_cases hc : Real.cos θ = 0
  · simp [generator,Real.cos_add_pi,hc]
  simp [generator,Real.cos_add_pi,hc,reverse_pair,div_neg]

theorem real_generator (G : Plane → ℂ) (κ h m θ p : ℝ) :
    leadingGen (generator G κ h m) θ p =
      Complex.I * ((κ*h^m/Real.cos θ:ℝ):ℂ) * ((G (slopePair h θ p)).re:ℂ) := by
  by_cases hc : Real.cos θ = 0
  · simp [leadingGen,starGen,generator,hc]
  simp only [leadingGen,starGen,generator,if_neg hc,map_mul,Complex.conj_I,
    Complex.conj_ofReal]
  rw [Complex.re_eq_add_conj]
  ring

theorem pair_continuous {θ p h : ℝ} (hh : 0 < h) (hc : Real.cos θ ≠ 0) :
    ContinuousAt (fun y : ℝ × ℝ => slopePair h y.1 y.2) (θ,p) := by
  let f := fun y : ℝ × ℝ => WithLp.ofLp (slopePair h y.1 y.2)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp
    (f:=f) (continuousAt_pi.mpr ?_)
  intro i
  have hcos : ContinuousAt (fun y : ℝ × ℝ => Real.cos y.1) (θ,p) :=
    (Real.continuous_cos.comp continuous_fst).continuousAt
  fin_cases i
  · change ContinuousAt (fun y : ℝ × ℝ => Real.tan y.1 / h) (θ,p)
    simp only [Real.tan_eq_sin_div_cos]
    exact ((Real.continuous_sin.comp continuous_fst).continuousAt.div hcos hc).div_const h
  change ContinuousAt (fun y : ℝ × ℝ => y.2/(h*Real.cos y.1)) (θ,p)
  exact continuous_snd.continuousAt.div
    (continuousAt_const.mul hcos) (mul_ne_zero hh.ne' hc)

theorem generator_agreement {c κ h m θ p : ℝ} {r D : ℕ}
    {q : Plane → ℝ} {G : Plane → ℂ} (hw : AreaWitness c r D q G)
    (hh : 0 < h) (hc : Real.cos θ ≠ 0)
    (hoff : slopePair h θ p ∉ tsupport (lineIntegral q)) :
    (fun y : ℝ × ℝ => generator G κ h m y.1 y.2) =ᶠ[𝓝 (θ,p)]
      fun y => -starGen (generator G κ h m) y.1 y.2 := by
  have hopen := (isClosed_tsupport (lineIntegral q)).isOpen_compl
  have hn := (pair_continuous hh hc).eventually (hopen.eventually_mem hoff)
  filter_upwards [hn] with y hy
  have h0 : lineIntegral q (slopePair h y.1 y.2) = 0 := by
    by_contra hz
    exact hy (subset_closure (show slopePair h y.1 y.2 ∈ Function.support (lineIntegral q)
      from hz))
  rw [hw.2.2.2.2.2.1] at h0
  have he : conj (G (slopePair h y.1 y.2)) = G (slopePair h y.1 y.2) := by
    apply Complex.ext <;> simp [h0]
  by_cases hv : Real.cos y.1 = 0
  · simp [generator,starGen,hv]
  simp only [starGen,generator,if_neg hv,map_mul,Complex.conj_I,Complex.conj_ofReal,he,
    neg_mul,neg_neg]

#print axioms reverse_intercept
#print axioms reverse_pair
#print axioms reverse_generator
#print axioms real_generator
#print axioms pair_continuous
#print axioms generator_agreement
end Helmholtz.Concentration.MetricPair
end
