import GeArcSquare

/-!
Lemma 5.6, lines 1792–1793 and 1842–1845. Classification C.
Combine the exact real and complex integrals with the separate
nonstationary part. All amplitudes and waves may vary with k.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def measured {b : ℝ} (κ k : ℝ) (p : Amp b) (f : ℝ → ℂ) (u e : ℂ) :=
  u*(p.wave κ + complexWave κ b f/(k:ℂ)) + e

def fieldPrice (b M A E : ℝ) := A + 4*(b+4)*M + E

variable {b κ k s M A E : ℝ}

theorem fieldPrice_pos (hb : 0 < b) (hm : 0 ≤ M) (ha : 0 < A) (he : 0 ≤ E) :
    0 < fieldPrice b M A E := by unfold fieldPrice; positivity

theorem real_residual (hk : 1 ≤ |κ|) (hs : 0 < s) (hK : 1 ≤ k)
    {u : ℂ} (ha : 0 ≤ A) (hp : |κ|^2*width |κ| * ‖u‖ ≤ A*loss |κ| s) :
    ‖u‖ ≤ A*width |κ| * reduced |κ| s k := by
  have hl := zero_lt_one.trans_le hk
  have hh := (reduced_bounds hk hs hK).2.2.1
  refine (scaled_to_width hl hp).trans ?_
  exact (le_of_eq (by ring : width |κ| * (width |κ|^2*(A*loss |κ| s)) =
    A*width |κ| * (width |κ|^2*loss |κ| s))).trans
    (mul_le_mul_of_nonneg_left hh (mul_nonneg ha (width_pos hl).le))

theorem complex_residual (hk : 1 ≤ |κ|) (hs : 0 < s) (hK : 1 ≤ k)
    (hb : 0 < b) (hm : 0 ≤ M) {f g : ℝ → ℂ} (hf : FirstC f g b)
    (hc : ∀ x ∈ sym b, ‖f x‖ ≤ M ∧ ‖g x‖ ≤ M) :
    ‖complexWave κ b f/(k:ℂ)‖ ≤ 4*(b+4)*M*width |κ| * reduced |κ| s k := by
  have hl := zero_lt_one.trans_le hk
  have ht := zero_lt_one.trans_le hK
  have hd := width_pos hl
  have hh := complex_first hd hb.le hm hf hc (width_scale hl)
  have hw := (reduced_bounds hk hs hK).2.2.2.1
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_eq_mul_inv,← one_div]
  exact mul_le_mul hh hw (by positivity) (by positivity)

theorem physical_error (hk : 1 ≤ |κ|) (hs : 0 < s) (hK : 1 ≤ k)
    (hb : 0 < b) (hm : 0 ≤ M) (ha : 0 < A) (hE : 0 ≤ E)
    {f g : ℝ → ℂ} (hf : FirstC f g b)
    (hc : ∀ x ∈ sym b, ‖f x‖ ≤ M ∧ ‖g x‖ ≤ M)
    {u e : ℂ} (hu : ‖u‖ = 1) (he : ‖e‖ ≤ E*(1/|κ|^2 + 1/(k*|κ|)))
    {p : Amp b} {v : ℝ}
    (hp : |κ|^2*width |κ| * ‖p.wave κ - approximation κ (p.f 0) v‖ ≤ A*loss |κ| s) :
    ‖measured κ k p f u e - u*approximation κ (p.f 0) v‖ ≤
      fieldPrice b M A E * width |κ| * reduced |κ| s k := by
  have h₁ := real_residual hk hs hK ha.le hp
  have h₂ := complex_residual hk hs hK hb hm hf hc
  have h₃ := he.trans (mul_le_mul_of_nonneg_left (nonstat_budget hk hs hK) hE)
  have hw : measured κ k p f u e - u*approximation κ (p.f 0) v =
      u*((p.wave κ - approximation κ (p.f 0) v) + complexWave κ b f/(k:ℂ)) + e := by
    unfold measured
    ring
  rw [hw]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,hu,one_mul]
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq
    (by unfold fieldPrice; ring)

#print axioms fieldPrice_pos
#print axioms real_residual
#print axioms complex_residual
#print axioms physical_error
end Helmholtz.Simple.FiniteMorse.RealArc
end
