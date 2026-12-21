import Mathlib
import Helmholtz.SimpleStationary

/-!
Section 5 of source/main.tex.  All geometric or scattering inputs occur in
the types of the lemmas using them.  The real variables s,t are arc length
coordinates on a whole period [0,L].  No smoothness across a diagonal seam
is inferred here.  We use the smooth, symmetric difference of travel times
which vanishes on the diagonal, exactly as in lines 1477–1479 and 1582.

The estimates below concern actual integrals, norms, and powers.  The ray
transform, Santaló's change of variables, the outgoing WKB construction,
and a uniform Morse expansion are separate obligations.
-/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace Helmholtz.Simple

/-! ### Mukhometov's inequality, lines 1560–1583 -/

/-- One fixed coordinate in the integration by parts at line 1582.
For a closed curve the two boundary products agree. -/
theorem periodic_parts {L : ℝ} {w wt ws wst : ℝ → ℝ}
    (hw : ∀ x, HasDerivAt w (ws x) x) (hwt : ∀ x, HasDerivAt wt (wst x) x)
    (hws : Continuous ws) (hwst : Continuous wst)
    (hp : w L * wt L = w 0 * wt 0) :
    (∫ x in (0 : ℝ)..L, w x * wst x) = -(∫ x in (0 : ℝ)..L, ws x * wt x) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hw x) (fun x _ => hwt x)
    (hws.intervalIntegrable _ _) (hwst.intervalIntegrable _ _), hp, sub_self, zero_sub]

/-- A swap isometry identifying the two endpoint derivatives need not be
specified by coordinates. The two comparison inequalities are the actual
geometric inputs at 1577–1581. The equality is the integrated parts formula. -/
theorem mukhometov_from_comparison
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (m₁ m₂ : E) (ws wt : F) (swap : F ≃ₗᵢ[ℝ] F) {A B : ℝ}
    (h₁ : 2 * Real.pi * inner ℝ m₁ (m₁ - m₂) ≤ A)
    (h₂ : 2 * Real.pi * inner ℝ m₂ (m₂ - m₁) ≤ B)
    (hparts : A + B = - inner ℝ ws wt)
    (hsym : swap ws = wt) :
    2 * Real.pi * ‖m₁ - m₂‖ ^ 2 ≤ ‖ws‖ ^ 2 := by
  have hsame : ‖wt‖ = ‖ws‖ := by rw [← hsym, swap.norm_map]
  calc
    2 * Real.pi * ‖m₁ - m₂‖ ^ 2 =
        2 * Real.pi * inner ℝ m₁ (m₁ - m₂) +
        2 * Real.pi * inner ℝ m₂ (m₂ - m₁) := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left,
              show m₂ - m₁ = -(m₁ - m₂) by abel, inner_neg_right]
          ring
    _ ≤ A + B := add_le_add h₁ h₂
    _ = - inner ℝ ws wt := hparts
    _ ≤ |inner ℝ ws wt| := neg_le_abs _
    _ ≤ ‖ws‖ * ‖wt‖ := abs_real_inner_le_norm _ _
    _ = ‖ws‖ ^ 2 := by rw [hsame, sq]

/-! ### Phase clipping and a diagonal version of Sobolev–Poincaré -/

/-- A genuine planar endpoint Sobolev theorem from Mathlib. The periodic
case used below is proved directly by anchored one-dimensional slices. -/
theorem plane_sobolev
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    eLpNorm u 2 volume ≤
      (eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 : ℝ≥0∞)
        * eLpNorm (fderiv ℝ u) 1 volume := by
  have h : NNReal.HolderConjugate
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) 2 := by
    simpa using NNReal.HolderConjugate.two_two
  simpa using eLpNorm_le_eLpNorm_fderiv_one volume hu hc h

def wave (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
def phaseGap (θ : ℝ) : ℝ := ‖wave θ - 1‖
def good (k t : ℝ) : ℝ := Real.sin (k * t) / k
def rest (k t : ℝ) : ℝ := t - good k t

theorem wave_unit (θ : ℝ) : ‖wave θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem gap_sq (θ : ℝ) : phaseGap θ ^ 2 = 2 * (1 - Real.cos θ) := by
  unfold phaseGap wave
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith only [Real.sin_sq_add_cos_sq θ]

/-- The normalization step at 1601–1602, with the difference phase θ
factored out of the two leading oscillations. -/
theorem normalize_amplitudes {a b c : ℝ} (θ : ℝ)
    (hc : 0 ≤ c) (ha : c ≤ a) (hb : c ≤ b) :
    c * phaseGap θ ≤ ‖(a : ℂ) * wave θ - (b : ℂ)‖ := by
  have hid : ‖(a : ℂ) * wave θ - (b : ℂ)‖ ^ 2 =
      (a - b) ^ 2 + a * b * phaseGap θ ^ 2 := by
    rw [gap_sq, Complex.sq_norm, Complex.normSq_apply]
    unfold wave
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    nlinarith only [congrArg (fun z : ℝ => a ^ 2 * z) (Real.sin_sq_add_cos_sq θ)]
  have hab : c * c ≤ a * b := mul_le_mul ha hb hc (hc.trans ha)
  have hs := mul_le_mul_of_nonneg_right hab (sq_nonneg (phaseGap θ))
  apply (sq_le_sq₀ (mul_nonneg hc (show 0 ≤ phaseGap θ from norm_nonneg _))
    (norm_nonneg _)).mp
  linarith only [hs, hid, sq_nonneg (a - b)]

theorem gap_upper (θ : ℝ) : phaseGap θ ≤ 2 * min 1 |θ| := by
  have h₁ : phaseGap θ ≤ 2 := by
    exact (norm_sub_le (wave θ) (1 : ℂ)).trans (by rw [wave_unit, norm_one]; norm_num)
  have h₂ : phaseGap θ ≤ |θ| := by
    unfold phaseGap wave
    rw [mul_comm (θ : ℂ), ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rcases le_total 1 |θ| with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith [abs_nonneg θ]

theorem good_bound {k : ℝ} (hk : 0 < k) (t : ℝ) :
    |good k t| ≤ phaseGap (k * t) / k := by
  have hs := Complex.abs_im_le_norm (wave (k * t) - 1)
  unfold good phaseGap
  rw [abs_div, abs_of_pos hk]
  apply div_le_div_of_nonneg_right _ hk.le
  simpa only [wave, Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_im]
    using hs

/-- The derivative identity of 1606 along any differentiable real curve. -/
theorem rest_deriv {k x d : ℝ} {w : ℝ → ℝ} (hk : 0 < k) (hw : HasDerivAt w d x) :
    HasDerivAt (fun t => rest k (w t)) (phaseGap (k * w x) ^ 2 / 2 * d) x := by
  have h := hw.sub (((hw.const_mul k).sin).div_const k)
  have he : phaseGap (k * w x) ^ 2 / 2 * d =
      d - Real.cos (k * w x) * (k * d) / k := by
    rw [gap_sq]
    field_simp
    <;> ring
  rw [he]
  exact h

/-- A whole period containing a zero controls either orientation of a slice. -/
theorem anchored_slice {L a b : ℝ} {f g : ℝ → ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) L) (hb : b ∈ Set.Icc (0 : ℝ) L)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) (hz : f a = 0) :
    |f b| ≤ ∫ t in (0 : ℝ)..L, |g t| := by
  have forward : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ L →
      |f y - f x| ≤ ∫ t in (0 : ℝ)..L, |g t| := by
    intro x y hx hxy hy
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hf t) (hg.intervalIntegrable x y)]
    exact (intervalIntegral.abs_integral_le_integral_abs hxy).trans
      (intervalIntegral.integral_mono_interval hx hxy hy
        (Filter.Eventually.of_forall fun t => abs_nonneg (g t))
        (hg.abs.intervalIntegrable _ _))
  rcases le_total a b with h | h
  · simpa [hz] using forward a b ha.1 h hb.2
  · simpa [hz] using forward b a hb.1 h ha.2

/-- Iterated integral in the arclength square. -/
def box (L : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, ∫ t in (0 : ℝ)..L, F s t

theorem box_mono {L : ℝ} (hL : 0 ≤ L) {F G : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (h : ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L, F s t ≤ G s t) :
    box L F ≤ box L G := by
  have cF := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF 0 L
  have cG := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hG 0 L
  apply intervalIntegral.integral_mono_on hL (cF.intervalIntegrable _ _) (cG.intervalIntegrable _ _)
  intro s hs
  exact intervalIntegral.integral_mono_on hL
    ((hF.uncurry_left s).intervalIntegrable _ _) ((hG.uncurry_left s).intervalIntegrable _ _)
    (h s hs)

theorem box_scale (L c : ℝ) (F : ℝ → ℝ → ℝ) :
    box L (fun s t => c * F s t) = c * box L F := by
  unfold box
  simp only [intervalIntegral.integral_const_mul]

/-- Exact L² estimate on a period square. Vanishing on just the diagonal
suffices. No planar compact-support theorem is used for this torus. -/
theorem symmetric_poincare {L : ℝ} (hL : 0 ≤ L) {v g : ℝ → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ s t, HasDerivAt (v s) (g s t) t)
    (hz : ∀ s, v s s = 0) (hsym : ∀ s t, v s t = v t s) :
    box L (fun s t => v s t ^ 2) ≤ (box L (fun s t => |g s t|)) ^ 2 := by
  let M := fun s => ∫ t in (0 : ℝ)..L, |g s t|
  have hM : Continuous M :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun s t => |g s t|) hg.abs 0 L
  have row : ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L, |v s t| ≤ M s :=
    fun s hs t ht => anchored_slice hs ht (hd s) (hg.uncurry_left s) (hz s)
  calc
    _ ≤ box L (fun s t => M s * M t) := by
      refine box_mono hL ?_ ?_ ?_
      · exact hv.pow 2
      · exact (hM.comp continuous_fst).mul (hM.comp continuous_snd)
      intro s hs t ht
      have col : |v s t| ≤ M t := by rw [hsym s t]; exact row t ht s hs
      rw [← sq_abs, sq]
      exact mul_le_mul (row s hs t ht) col (abs_nonneg _) ((abs_nonneg _).trans (row s hs t ht))
    _ = _ := by
      change (∫ s in (0 : ℝ)..L, ∫ t in (0 : ℝ)..L, M s * M t) =
        (∫ s in (0 : ℝ)..L, M s) ^ 2
      simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, sq]

/-- Squared phase mismatch at source lines 1604–1614. -/
def phaseEnergy (k : ℝ) (w : ℝ → ℝ → ℝ) (s t : ℝ) :=
  phaseGap (k * w s t) ^ 2

def remSlope (k : ℝ) (w d : ℝ → ℝ → ℝ) (s t : ℝ) :=
  phaseEnergy k w s t / 2 * d s t

theorem gap_continuous : Continuous phaseGap := by
  unfold phaseGap wave
  fun_prop

theorem energy_continuous (k : ℝ) {w : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w)) :
    Continuous (Function.uncurry (phaseEnergy k w)) :=
  (gap_continuous.comp (continuous_const.mul hw : Continuous fun p : ℝ × ℝ => k * w p.1 p.2)).pow 2

/-- If |∂ₜ w| ≤ G, the coefficient of ∂ₜ w in the clipped remainder
is ≤ |exp(ikw) − 1|, since that modulus never exceeds two. -/
theorem slope_bounds {k G : ℝ} {w d : ℝ → ℝ → ℝ} {s t : ℝ}
    (hd : |d s t| ≤ G) :
    |remSlope k w d s t| ≤ G / 2 * phaseEnergy k w s t ∧
    remSlope k w d s t ^ 2 ≤ G ^ 2 * phaseEnergy k w s t := by
  have hn : 0 ≤ phaseGap (k * w s t) := norm_nonneg _
  have hu : phaseGap (k * w s t) ≤ 2 :=
    (gap_upper _).trans (by linarith [min_le_left (1 : ℝ) |k * w s t|])
  have hG := (abs_nonneg _).trans hd
  have h₁ : |remSlope k w d s t| ≤ G / 2 * phaseEnergy k w s t := by
    unfold remSlope phaseEnergy
    rw [abs_mul, abs_of_nonneg (show 0 ≤ phaseGap (k * w s t) ^ 2 / 2 by positivity)]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)
  refine ⟨h₁, ?_⟩
  have h₂ : |remSlope k w d s t| ≤ G * phaseGap (k * w s t) := by
    apply h₁.trans
    unfold phaseEnergy
    have hab : phaseGap (k * w s t) ^ 2 / 2 ≤ phaseGap (k * w s t) := by
      nlinarith only [mul_le_mul_of_nonneg_left hu hn]
    linarith only [mul_le_mul_of_nonneg_left hab hG]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs, mul_pow] at hs
  exact hs

/-- Exact integral estimates for the initial choice of u and v, line 1606.
The expensive WKB estimate need only control the single phase energy on
the right, and no geometric hypotheses are hidden in a continuity class. -/
theorem clip_integrals {L k G : ℝ} {w d : ℝ → ℝ → ℝ}
    (hL : 0 ≤ L) (hk : 0 < k)
    (hw : Continuous (Function.uncurry w)) (hd : Continuous (Function.uncurry d))
    (hder : ∀ s t, HasDerivAt (w s) (d s t) t)
    (hz : ∀ s, w s s = 0) (hsym : ∀ s t, w s t = w t s)
    (hgrad : ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L, |d s t| ≤ G) :
    box L (fun s t => good k (w s t) ^ 2) ≤ (1 / k) ^ 2 * box L (phaseEnergy k w) ∧
    box L (fun s t => |remSlope k w d s t|) ≤ G / 2 * box L (phaseEnergy k w) ∧
    box L (fun s t => remSlope k w d s t ^ 2) ≤ G ^ 2 * box L (phaseEnergy k w) ∧
    box L (fun s t => rest k (w s t) ^ 2) ≤ (G / 2 * box L (phaseEnergy k w)) ^ 2 := by
  have hE := energy_continuous k hw
  have hU : Continuous (fun p : ℝ × ℝ => good k (w p.1 p.2)) := by
    have hu : Continuous (good k) := by unfold good; fun_prop
    exact hu.comp hw
  have hS : Continuous (Function.uncurry (remSlope k w d)) := (hE.div_const 2).mul hd
  have h₁ : box L (fun s t => |remSlope k w d s t|) ≤ G / 2 * box L (phaseEnergy k w) := by
    rw [← box_scale]
    refine box_mono hL ?_ ?_ ?_
    · exact hS.abs
    · exact continuous_const.mul hE
    · exact fun s hs t ht => (slope_bounds (k := k) (w := w) (d := d) (s := s) (t := t)
        (hgrad s hs t ht)).1
  refine ⟨?_, h₁, ?_, ?_⟩
  · rw [← box_scale]
    refine box_mono hL ?_ ?_ ?_
    · exact hU.pow 2
    · exact continuous_const.mul hE
    · intro s _ t _
      have hb := pow_le_pow_left₀ (abs_nonneg _) (good_bound hk (w s t)) 2
      rw [sq_abs, div_pow] at hb
      unfold phaseEnergy
      exact hb.trans_eq (by ring)
  · rw [← box_scale]
    refine box_mono hL ?_ ?_ ?_
    · exact hS.pow 2
    · exact continuous_const.mul hE
    · exact fun s hs t ht => (slope_bounds (k := k) (w := w) (d := d) (s := s) (t := t)
        (hgrad s hs t ht)).2
  · have hp := symmetric_poincare hL (v := fun s t => rest k (w s t)) (g := remSlope k w d)
      (hw.sub hU) hS (fun s t => rest_deriv hk (hder s t))
      (fun s => by simp [rest, good, hz s]) (fun s t => by rw [hsym s t])
    have hn : 0 ≤ box L (fun s t => |remSlope k w d s t|) :=
      intervalIntegral.integral_nonneg_of_forall hL fun _ =>
        intervalIntegral.integral_nonneg_of_forall hL fun _ => abs_nonneg _
    exact hp.trans (pow_le_pow_left₀ hn h₁ 2)

/-- Power inversion used at 1616. The exponent m is a real number.
Taking Y = 0 or D = 0 causes no division by zero. -/
theorem phase_power {Y C D m : ℝ} (hY : 0 ≤ Y) (hC : 0 ≤ C) (hD : 0 ≤ D) (hm : 1 < m)
    (hp : Y ≤ C * D ^ 2 * Y ^ ((m - 1) / (m + 1))) :
    Y ≤ C ^ ((m + 1) / 2) * D ^ (m + 1) := by
  rcases hY.eq_or_lt with h0 | hy
  · rw [← h0]; positivity
  have hpos : 0 < m + 1 := by linarith
  have hq : Y ^ (2 / (m + 1)) ≤ C * D ^ 2 := by
    apply (mul_le_mul_iff_of_pos_right
      (Real.rpow_pos_of_pos hy ((m - 1) / (m + 1)))).mp
    rw [← Real.rpow_add hy, show 2 / (m + 1) + (m - 1) / (m + 1) = 1 by
      field_simp <;> ring, Real.rpow_one]
    exact hp
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hY _) hq
    (show 0 ≤ (m + 1) / 2 by positivity)
  rw [← Real.rpow_mul hY, show 2 / (m + 1) * ((m + 1) / 2) = 1 by field_simp <;> ring,
      Real.rpow_one, Real.mul_rpow hC (sq_nonneg D),
      ← Real.rpow_natCast_mul hD, show (↑(2 : ℕ) : ℝ) * ((m + 1) / 2) = m + 1 by
        push_cast; ring] at h
  exact h

/-- A genuine dichotomy. In the left case replace (u,v) by (w,0).
The D^(m+1) bound for the original remainder is used only on the right. -/
theorem phase_dichotomy {Y U V D k C m : ℝ}
    (hk : 0 < k) (hY : 0 ≤ Y) (hC : 0 ≤ C) (hD : 0 ≤ D) (hm : 1 < m)
    (htri : Y ≤ U + V) (hu : U ≤ D / k)
    (hv : V ≤ C / 2 * D ^ 2 * Y ^ ((m - 1) / (m + 1))) :
    (Y ≤ 2 * U ∧ Y ≤ 2 * D / k) ∨
    (2 * U < Y ∧ Y ≤ C ^ ((m + 1) / 2) * D ^ (m + 1)) := by
  rcases le_or_gt Y (2 * U) with h | h
  · left
    refine ⟨h, ?_⟩
    rw [mul_div_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  · right
    exact ⟨h, phase_power hY hC hD hm (by linarith only [h, htri, hv])⟩

/-- Substitution at line 1617, used in the nonlinear branch.
D² times the resulting gradient bound has order D^(m+1), and D times
that bound has order D^m. -/
theorem phase_substitution {Y A D m : ℝ}
    (hY : 0 ≤ Y) (hA : 0 ≤ A) (hD : 0 ≤ D) (hm : 1 < m)
    (hy : Y ≤ A * D ^ (m + 1)) :
    Y ^ ((m - 1) / (m + 1)) ≤ A ^ ((m - 1) / (m + 1)) * D ^ (m - 1) ∧
    D ^ 2 * D ^ (m - 1) = D ^ (m + 1) ∧ D * D ^ (m - 1) = D ^ m := by
  have hp : 0 < m + 1 := by linarith
  have hm' : 0 ≤ m - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := Real.rpow_le_rpow hY hy (div_nonneg hm' hp.le)
    rw [Real.mul_rpow hA (Real.rpow_nonneg hD _), ← Real.rpow_mul hD,
      show (m + 1) * ((m - 1) / (m + 1)) = m - 1 by field_simp] at h
    exact h
  · rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg hD (by positivity) hm']
    congr 1
    push_cast
    ring
  · calc
      D * D ^ (m - 1) = D ^ (1 : ℝ) * D ^ (m - 1) := by rw [Real.rpow_one]
      _ = D ^ m := by rw [← Real.rpow_add_of_nonneg hD zero_le_one hm',
        show 1 + (m - 1) = m by ring]

/-! ### Finite-regularity phase estimates, lines 1762–1847 -/

/-- The difference of the Jacobi quotients in 1763–1769, when the
Wronskian has fixed the orientation. -/
theorem jacobi_difference {cx cz jx jz j μ : ℝ}
    (hx : 0 < jx) (hz : 0 < jz) (hw : cx * jz - cz * jx = j) :
    μ ^ 2 * (cx / jx - cz / jz) = μ ^ 2 * j / (jx * jz) := by
  rw [← hw]
  field_simp
  <;> ring

/-- Small-s dyadic summation at 1839–1843. The two dominating grids
start at the threshold s^(-1/3), one descending and one ascending. -/
theorem small_scale_envelope {s : ℝ} (hs : 0 < s) :
    s * (∑' i : ℕ, (s ^ (-(1 : ℝ) / 3) * (1 / 2 : ℝ) ^ i) ^ 2) +
      (∑' i : ℕ, s ^ ((1 : ℝ) / 3) * (1 / 2 : ℝ) ^ i) =
      (10 / 3 : ℝ) * s ^ ((1 : ℝ) / 3) := by
  have hid : s * (s ^ (-(1 : ℝ) / 3)) ^ 2 = s ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_mul_natCast hs.le]
    calc
      _ = s ^ (1 : ℝ) * s ^ (-(1 : ℝ) / 3 * ↑(2 : ℕ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs]; congr 1; norm_num
  have hsq (i : ℕ) : ((1 / 2 : ℝ) ^ i) ^ 2 = (1 / 4 : ℝ) ^ i := by
    rw [← pow_mul, Nat.mul_comm i 2, pow_mul]; norm_num
  simp only [mul_pow, hsq, tsum_mul_left]
  rw [tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num),
    tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
  linarith only [hid]

/-- Uniform shell majorant for the large-s branch, 1811–1813.
The two factors decay geometrically away from the scale ζ=1. -/
theorem large_scale_envelope {z s : ℝ} (hz : 0 < z) (hs : 0 < s) :
    min 1 (z / s) * min (z ^ 3) z⁻¹ ≤
      (Real.sqrt s)⁻¹ * min (Real.sqrt z) (Real.sqrt z)⁻¹ := by
  have hq : 0 ≤ z / s := by positivity
  have hu : min 1 (z / s) ≤ Real.sqrt (z / s) := by
    rcases le_total 1 (Real.sqrt (z / s)) with h | h
    · exact (min_le_left _ _).trans h
    · apply (min_le_right _ _).trans
      nlinarith only [Real.sq_sqrt hq, mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (z / s))]
  have hv : min (z ^ 3) z⁻¹ ≤ 1 := by
    rcases le_total z 1 with h | h
    · exact (min_le_left _ _).trans (pow_le_one₀ hz.le h)
    · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h)
  rw [Real.sqrt_div hz.le] at hu
  have hs' : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hz' : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  calc
    _ ≤ (Real.sqrt z / Real.sqrt s) * min (z ^ 3) z⁻¹ :=
      mul_le_mul_of_nonneg_right hu (le_min (by positivity) (by positivity))
    _ = (Real.sqrt s)⁻¹ * (Real.sqrt z * min (z ^ 3) z⁻¹) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hs'.le)
      apply le_min
      · exact mul_le_of_le_one_right hz'.le hv
      · calc
          _ ≤ Real.sqrt z * z⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hz'.le
          _ = (Real.sqrt z)⁻¹ := by
            field_simp
            <;> nlinarith [Real.sq_sqrt hz.le]

/-- Only the reality of the leading and second coefficients is used
to remove the cross term in line 1845. -/
theorem real_imaginary_cancellation (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]

/-- An explicit error estimate for the squared modulus, including the
unimodular common oscillation. b already includes the factor λ⁻¹. -/
theorem morse_error (a b : ℝ) (q r : ℂ) (hq : ‖q‖ = 1) :
    |‖q * ((a : ℂ) + (b : ℂ) * Complex.I) + r‖ ^ 2 - a ^ 2| ≤
      b ^ 2 + ‖r‖ * (2 * (|a| + |b|) + ‖r‖) := by
  let z := q * ((a : ℂ) + (b : ℂ) * Complex.I)
  have hm : ‖z‖ = ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
    unfold z
    rw [norm_mul, hq, one_mul]
  have hc : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [hm, real_imaginary_cancellation]
  have hb : ‖z‖ ≤ |a| + |b| := by
    rw [hm]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs])
  have hd : |‖z + r‖ - ‖z‖| ≤ ‖r‖ := by
    simpa using abs_norm_sub_norm_le (z + r) z
  have he : ‖z + r‖ + ‖z‖ ≤ 2 * (|a| + |b|) + ‖r‖ :=
    by linarith only [hb, norm_add_le z r]
  change |‖z + r‖ ^ 2 - a ^ 2| ≤ _
  rw [show ‖z + r‖ ^ 2 - a ^ 2 =
    b ^ 2 + (‖z + r‖ - ‖z‖) * (‖z + r‖ + ‖z‖) by linarith only [hc]]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (sq_nonneg b), abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg (z+r)) (norm_nonneg z))]
  exact add_le_add le_rfl (mul_le_mul hd he (by positivity) (norm_nonneg _))

/-! ### Positive kernels and radial Schur majorants, lines 1866–1914 -/

theorem partition_correlation {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i)
    (hf₂ : ∑ i ∈ S, f i ^ 2 = 1) (hg₂ : ∑ i ∈ S, g i ^ 2 = 1) :
    0 ≤ ∑ i ∈ S, f i * g i ∧ ∑ i ∈ S, f i * g i ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hf i hi) (hg i hi)
  · have h := Finset.sum_mul_sq_le_sq_mul_sq S f g
    rw [hf₂, hg₂] at h
    nlinarith only [h, sq_nonneg ((∑ i ∈ S, f i * g i) - 1)]

/-- Leading contribution for one orientation, after cancellation of the
two endpoint Jacobi factors. Taking w=1 gives the weighted kernel and
taking w=μ removes that weight. The partition factors have already squared. -/
theorem oriented_kernel {ι : Type*} (S : Finset ι) (χ : ι → ℝ)
    {jx jz j μ w : ℝ} (hx : 0 < jx) (hz : 0 < jz) (hj : 0 < j) (hμ : 0 < μ)
    (hχ : ∑ i ∈ S, χ i ^ 2 = 1) :
    (∑ i ∈ S,
        (χ i) ^ 2 * (2 * Real.pi * w ^ 2 * (8 * Real.pi * jx)⁻¹ * (8 * Real.pi * jz)⁻¹ /
          (μ ^ 2 * j / (jx * jz)))) =
      w ^ 2 / (32 * Real.pi * μ ^ 2 * j) := by
  rw [← Finset.sum_mul, hχ, one_mul]
  have hπ := Real.pi_pos
  field_simp
  <;> ring

/-- The three normalized integrals on the right of 1900–1901. The last
two are split at s=1. The comparison of the original kernel with these
radial majorants and the polar change of variables are separate steps. -/
theorem radial_integrals :
    (∫ x : ℝ in Set.Ioi (1 : ℝ), x ^ (-(5 : ℝ) / 4)) +
      (∫ x in (0 : ℝ)..1, x ^ (-(2 : ℝ) / 3)) +
      (∫ x : ℝ in Set.Ioi (1 : ℝ), x ^ (-(4 : ℝ) / 3)) = 10 := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one,
    integral_rpow (Or.inl (by norm_num)), integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one,
    Real.zero_rpow (by norm_num)]
  norm_num

/-- Pure quadratic part of line 1912.  λ₀ is the lower constant for
the weighted quadratic form. No injectivity is asserted here. -/
theorem stationary_from_forms {H Z X t c e A B : ℝ}
    (hZ : 0 ≤ Z) (hX : 0 ≤ X) (ht : 0 ≤ t) (hc : 0 < c) (he : 0 ≤ e)
    (hlo : (c * H) ^ 2 ≤ A) (hhi : B ≤ Z ^ 2)
    (herr : |A - B| ≤ (e * t * X) ^ 2) :
    H ≤ (Z + e * t * X) / c := by
  rw [le_div_iff₀ hc, mul_comm H c]
  have h₁ := (le_abs_self _).trans herr
  have h₂ : 0 ≤ e * t * X := by positivity
  exact Stationary.form_recovery hZ h₂ hlo hhi h₁

/-- Recover the normal-operator pairing from the second kernel formula
in 1891, with the full factor 32π. -/
theorem test_normal_from_error {N B E Z V err : ℝ}
    (hid : B = N / (32 * Real.pi) + E)
    (hp : |B| ≤ Z * V) (he : |E| ≤ err) :
    |N| ≤ 32 * Real.pi * (Z * V + err) := by
  have hπ := Real.pi_pos
  have hn : N = 32 * Real.pi * (B - E) := by
    rw [hid, add_sub_cancel_right]
    field_simp
  rw [hn, abs_mul, abs_of_pos (show 0 < 32 * Real.pi by positivity)]
  have hbe : |B - E| ≤ |B| + |E| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le B (-E)
  exact mul_le_mul_of_nonneg_left (hbe.trans (add_le_add hp he)) (by positivity)

/-! ### Assembly of Lemma 5.4, using only one derivative by symmetry -/

theorem box_add (L : ℝ) {F G : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G)) :
    box L (fun s t => F s t + G s t) = box L F + box L G := by
  have cF := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF 0 L
  have cG := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hG 0 L
  unfold box
  rw [← intervalIntegral.integral_add (cF.intervalIntegrable _ _) (cG.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun s _ =>
    intervalIntegral.integral_add ((hF.uncurry_left s).intervalIntegrable _ _)
      ((hG.uncurry_left s).intervalIntegrable _ _)

theorem box_square_split {L : ℝ} (hL : 0 ≤ L) {w u : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w)) (hu : Continuous (Function.uncurry u)) :
    box L (fun s t => w s t ^ 2) ≤
      2 * box L (fun s t => u s t ^ 2) + 2 * box L (fun s t => (w s t - u s t) ^ 2) := by
  rw [← box_scale, ← box_scale]
  let U := fun s t => 2 * u s t ^ 2
  let V := fun s t => 2 * (w s t - u s t) ^ 2
  have hU : Continuous (Function.uncurry U) := continuous_const.mul (hu.pow 2)
  have hV : Continuous (Function.uncurry V) := continuous_const.mul ((hw.sub hu).pow 2)
  rw [← box_add L hU hV]
  refine box_mono hL ?_ (hU.add hV) ?_
  · exact hw.pow 2
  · intro s _ t _
    unfold U V
    nlinarith only [sq_nonneg (w s t - 2 * u s t)]

/-- The decomposition in 1593–1598 in squared and coordinate form.
For symmetric functions the other coordinate has the swapped derivative.
The bounds for v and ∂v give the inhomogeneous H¹ estimate when D ≤ 1. -/
def Clipped (w : ℝ → ℝ → ℝ) (L k m D J : ℝ) : Prop :=
  ∃ u v g : ℝ → ℝ → ℝ,
    (∀ s t, w s t = u s t + v s t) ∧ (∀ s t, v s t = v t s) ∧
    Continuous (Function.uncurry u) ∧ Continuous (Function.uncurry v) ∧
    Continuous (Function.uncurry g) ∧
    (∀ s t, HasDerivAt (v s) (g s t) t) ∧
    (∀ s t, HasDerivAt (fun x => v x t) (g t s) s) ∧
    box L (fun s t => u s t ^ 2) ≤ (2 * (D / k)) ^ 2 ∧
    box L (fun s t => v s t ^ 2) ≤ (J / 2 * D ^ (m + 1)) ^ 2 ∧
    box L (fun s t => |g s t|) ≤ J / 2 * D ^ (m + 1) ∧
    box L (fun s t => g s t ^ 2) ≤ (J * D ^ m) ^ 2

/-- Main clipping result, prior to using boundary rigidity for X.
D includes the constant in the phase-data bound of 1602.
The input Y is the nonnegative square root of the actual travel-time energy. -/
theorem phaseband {L k m C D Y : ℝ} {w d : ℝ → ℝ → ℝ}
    (hL : 0 ≤ L) (hk : 0 < k) (hm : 1 < m) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hY : 0 ≤ Y)
    (hw : Continuous (Function.uncurry w)) (hd : Continuous (Function.uncurry d))
    (hder : ∀ s t, HasDerivAt (w s) (d s t) t)
    (hz : ∀ s, w s s = 0) (hsym : ∀ s t, w s t = w t s)
    (hgrad : ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L,
      |d s t| ≤ C * Y ^ ((m - 1) / (m + 1)))
    (hdata : box L (phaseEnergy k w) ≤ D ^ 2)
    (henergy : box L (fun s t => w s t ^ 2) = Y ^ 2) :
    let A := C ^ ((m + 1) / 2)
    let J := C * A ^ ((m - 1) / (m + 1))
    Y ≤ 2 * (D / k) + A * D ^ (m + 1) ∧ Clipped w L k m D J := by
  let α := (m - 1) / (m + 1)
  let A := C ^ ((m + 1) / 2)
  let J := C * A ^ α
  let G := C * Y ^ α
  have hA : 0 ≤ A := Real.rpow_nonneg hC _
  have hJ : 0 ≤ J := mul_nonneg hC (Real.rpow_nonneg hA _)
  have hG : 0 ≤ G := mul_nonneg hC (Real.rpow_nonneg hY _)
  have hdk := div_nonneg hD hk.le
  change Y ≤ 2 * (D / k) + A * D ^ (m + 1) ∧ Clipped w L k m D J
  rcases le_or_gt Y (2 * (D / k)) with hsmall | hlarge
  · refine ⟨hsmall.trans (le_add_of_nonneg_right (by positivity)), w,
      (fun _ _ => 0), (fun _ _ => 0), by simp, by simp, hw, continuous_const,
      continuous_const, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ t => hasDerivAt_const t 0
    · exact fun s _ => hasDerivAt_const s 0
    · rw [henergy]
      exact pow_le_pow_left₀ hY hsmall 2
    · simpa [box] using sq_nonneg (J / 2 * D ^ (m + 1))
    · simpa [box] using (show 0 ≤ J / 2 * D ^ (m + 1) by positivity)
    · simpa [box] using sq_nonneg (J * D ^ m)
  obtain ⟨hu, hv, hg, hrest⟩ := clip_integrals hL hk hw hd hder hz hsym hgrad
  have hE : 0 ≤ box L (phaseEnergy k w) :=
    intervalIntegral.integral_nonneg_of_forall hL fun _ =>
      intervalIntegral.integral_nonneg_of_forall hL fun _ => sq_nonneg _
  have hU : box L (fun s t => good k (w s t) ^ 2) ≤ (D / k) ^ 2 := by
    exact (hu.trans (mul_le_mul_of_nonneg_left hdata (sq_nonneg _))).trans_eq (by ring)
  have hV : box L (fun s t => rest k (w s t) ^ 2) ≤ (G / 2 * D ^ 2) ^ 2 :=
    hrest.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hdata (by positivity)) 2)
  have hc : Continuous (good k) := by unfold good; fun_prop
  have hsplit := box_square_split hL (u := fun s t => good k (w s t)) hw (hc.comp hw)
  rw [henergy] at hsplit
  have hdiff : (2 * (D / k)) ^ 2 ≤ Y ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlarge.le 2
  have hs : Y ≤ G * D ^ 2 := by
    unfold rest at hV
    have hsq : Y ^ 2 ≤ (G * D ^ 2) ^ 2 := by
      linarith only [hsplit, hdiff, hU, hV]
    exact (sq_le_sq₀ hY (by positivity)).mp hsq
  have hy : Y ≤ A * D ^ (m + 1) := by
    apply phase_power hY hC hD hm
    exact hs.trans_eq (by unfold G α; ring)
  obtain ⟨hp, hp₂, hp₁⟩ := phase_substitution hY hA hD hm hy
  have hGJ : G ≤ J * D ^ (m - 1) := by
    unfold G J α
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hC
  have hlow : G / 2 * D ^ 2 ≤ J / 2 * D ^ (m + 1) := by
    rw [← hp₂]
    linarith only [mul_le_mul_of_nonneg_right hGJ (sq_nonneg D)]
  have hhigh : G * D ≤ J * D ^ m := by
    rw [← hp₁]
    linarith only [mul_le_mul_of_nonneg_right hGJ hD]
  refine ⟨hy.trans (le_add_of_nonneg_left (by positivity)),
    (fun s t => good k (w s t)), (fun s t => rest k (w s t)), remSlope k w d,
    ?_, ?_, hc.comp hw, hw.sub (hc.comp hw),
    ((energy_continuous k hw).div_const 2).mul hd,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t; unfold rest; ring
  · exact fun s t => congrArg (rest k) (hsym s t)
  · exact fun s t => rest_deriv hk (hder s t)
  · intro s t
    have eq : (fun x => rest k (w x t)) = (fun x => rest k (w t x)) :=
      funext fun x => congrArg (rest k) (hsym x t)
    rw [eq]
    exact rest_deriv hk (hder t s)
  · exact hU.trans (pow_le_pow_left₀ hdk (by linarith only [hdk]) 2)
  · exact hV.trans (pow_le_pow_left₀ (by positivity) hlow 2)
  · exact (hv.trans (mul_le_mul_of_nonneg_left hdata (by positivity))).trans hlow
  · apply (hg.trans (mul_le_mul_of_nonneg_left hdata (sq_nonneg _))).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hhigh 2

/-- A symmetric representative has twice its second-coordinate derivative
energy in the full gradient.  This form is convenient before swapping
the integration variables. -/
def H1Energy (L : ℝ) (v g : ℝ → ℝ → ℝ) : ℝ :=
  box L (fun s t => v s t ^ 2) + 2 * box L (fun s t => g s t ^ 2)

/-- The H¹ estimate in the small-data branch of 1597. -/
theorem clipped_H1 {L k m D J : ℝ} {w : ℝ → ℝ → ℝ}
    (hm : 1 < m) (hD : 0 ≤ D) (hD₁ : D ≤ 1) (hJ : 0 ≤ J) (hc : Clipped w L k m D J) :
    ∃ u v g : ℝ → ℝ → ℝ, (∀ s t, w s t = u s t + v s t) ∧
      (∀ s t, HasDerivAt (v s) (g s t) t) ∧
      box L (fun s t => u s t ^ 2) ≤ (2 * (D / k)) ^ 2 ∧
      H1Energy L v g ≤ (3 / 2 * J * D ^ m) ^ 2 := by
  obtain ⟨u, v, g, hw, _, _, _, _, hd, _, hu, hv, _, hg⟩ := hc
  refine ⟨u, v, g, hw, hd, hu, ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_ge' hD hD₁
    (show 0 ≤ m by linarith) (show m ≤ m + 1 by linarith)
  have hv' := hv.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h (show 0 ≤ J / 2 by positivity)) 2)
  unfold H1Energy
  linarith only [hv', hg]

/-- When D≥1 take u=0, v=w. A uniform H¹ bound is enough, with no
loss of a power of D. -/
theorem large_H1 {L D J m : ℝ} {w d : ℝ → ℝ → ℝ}
    (hD : 1 ≤ D) (hm : 1 < m) (hJ : 0 ≤ J)
    (hw : H1Energy L w d ≤ J ^ 2) (hd : box L (fun s t => |d s t|) ≤ J) :
    H1Energy L w d ≤ (J * D ^ m) ^ 2 ∧
    box L (fun s t => |d s t|) ≤ J * D ^ (m + 1) := by
  exact ⟨hw.trans (pow_le_pow_left₀ hJ
    (le_mul_of_one_le_right hJ (Real.one_le_rpow hD (by linarith))) 2),
    hd.trans (le_mul_of_one_le_right hJ (Real.one_le_rpow hD (by linarith)))⟩

/-- Last estimate of 1591. M controls the conversion from the difference
of square roots to the difference of the media, and P is the H⁵
interpolation constant for the tangential derivative. -/
theorem phase_to_medium {X Y W T M P : ℝ} (hY : 0 ≤ Y) (hT : 0 ≤ T)
    (hM : 0 ≤ M) (hX : X ≤ M * W) (hW : 0 ≤ W)
    (hrig : 2 * Real.pi * W ^ 2 ≤ T ^ 2) (hi : T ≤ P * Y ^ ((4 : ℝ) / 5)) :
    X ≤ M * P * Y ^ ((4 : ℝ) / 5) := by
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hwt := (sq_le_sq₀ hW hT).mp ((le_mul_of_one_le_left (sq_nonneg _) hπ).trans hrig)
  rw [mul_assoc]
  exact hX.trans (mul_le_mul_of_nonneg_left (hwt.trans hi) hM)

/-! ### From the normalized Morse expansion to Lemma 5.6 -/

def morseWeight (L s : ℝ) : ℝ :=
  L ^ (-(1 : ℝ) / 4) + min (s ^ ((1 : ℝ) / 3)) (s ^ (-(1 : ℝ) / 3))

theorem morse_weight_bounds {L s : ℝ} (hL : 1 ≤ L) (hs : 0 < s) :
    1 / L ≤ morseWeight L s ∧ morseWeight L s ≤ 2 := by
  have h₁ : 1 / L ≤ L ^ (-(1 : ℝ) / 4) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h₂ : L ^ (-(1 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have h₃ : min (s ^ ((1 : ℝ) / 3)) (s ^ (-(1 : ℝ) / 3)) ≤ 1 := by
    rcases le_total s 1 with h | h
    · exact (min_le_left _ _).trans (Real.rpow_le_one hs.le h (by norm_num))
    · exact (min_le_right _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num))
  unfold morseWeight
  exact ⟨h₁.trans (le_add_of_nonneg_right (by positivity)), by linarith only [h₂, h₃]⟩

/-- Here L=λ, a² is the sum over the critical points on the arc, and
b is the real quadratic coefficient. The hypothesis on r consists of
the normalized errors in 1802 and 1846, still before squaring.
No phase sign or complex cancellation is assumed in the conclusion. -/
theorem finitephase_from_expansion {L k s C a b M : ℝ} {I q r : ℂ}
    (hL : 1 ≤ L) (hk : 1 ≤ k) (hs : 0 < s) (hC : 0 ≤ C)
    (ha : |a| ≤ C) (hb : |b| ≤ C) (hq : ‖q‖ = 1)
    (hM : a ^ 2 = M)
    (hI : I = (Real.sqrt (2 * Real.pi / L) : ℂ) *
      (q * ((a : ℂ) + ((b / L : ℝ) : ℂ) * Complex.I) + r))
    (hr : ‖r‖ ≤ C * (morseWeight L s / L + 1 / k)) :
    |‖I‖ ^ 2 - 2 * Real.pi / L * M| ≤
      16 * Real.pi * C ^ 2 * (morseWeight L s / L ^ 2 + 1 / (k * L)) := by
  let E := morseWeight L s / L + 1 / k
  have hL₀ := zero_lt_one.trans_le hL
  have hk₀ := zero_lt_one.trans_le hk
  have hw := morse_weight_bounds hL hs
  have he₁ : 1 / L ^ 2 ≤ E := by
    have h₁ := div_le_div_of_nonneg_right hw.1 hL₀.le
    unfold E
    exact (show 1 / L ^ 2 = 1 / L / L by ring).trans_le
      (h₁.trans (le_add_of_nonneg_right (by positivity)))
  have he₀ : 0 ≤ E := (show 0 ≤ 1 / L ^ 2 by positivity).trans he₁
  have he₂ : E ≤ 3 := by
    have h₁ := (div_le_div_of_nonneg_right hw.2 hL₀.le).trans
      (div_le_self (by norm_num : (0 : ℝ) ≤ 2) hL)
    have h₂ := div_le_self (zero_le_one : (0 : ℝ) ≤ 1) hk
    unfold E
    linarith only [h₁, h₂]
  have hb₁ : |b / L| ≤ C := by
    rw [abs_div, abs_of_pos hL₀]
    exact (div_le_self (abs_nonneg b) hL).trans hb
  have hb₂ : (b / L) ^ 2 ≤ C ^ 2 * E := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hsq
    rw [div_pow]
    exact (div_le_div_of_nonneg_right hsq (sq_nonneg L)).trans
      ((show C ^ 2 / L ^ 2 = C ^ 2 * (1 / L ^ 2) by ring).trans_le
        (mul_le_mul_of_nonneg_left he₁ (sq_nonneg C)))
  have hr' : ‖r‖ ≤ C * E := hr
  have hr₂ : 2 * (|a| + |b / L|) + ‖r‖ ≤ 7 * C := by
    linarith only [ha, hb₁, hr', mul_le_mul_of_nonneg_left he₂ hC]
  have hm := (morse_error a (b / L) q r hq).trans (add_le_add hb₂
    (mul_le_mul hr' hr₂ (by positivity) (mul_nonneg hC he₀)))
  have hπ := Real.pi_pos
  rw [hI, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), ← hM, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi / L)]
  apply (mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * Real.pi / L by positivity)).trans_eq
  unfold E
  ring


/-- The actual single-arc oscillatory integral of line 1753,
parametrized by arclength. Regularity and support of the amplitudes
are hypotheses for obtaining the coordinate expansion, not used in
the final squaring step. -/
def arcIntegral (L k : ℝ) (φ A : ℝ → ℝ) (B : ℝ → ℂ) : ℂ :=
  ∫ y in (0 : ℝ)..L, wave (k * φ y) * ((A y : ℂ) + (k : ℂ)⁻¹ * B y)

def criticalMass (A ψ₂ : ℝ → ℝ) (yPlus yMinus : ℝ) : ℝ :=
  A yPlus ^ 2 / |ψ₂ yPlus| + A yMinus ^ 2 / |ψ₂ yMinus|

/-- A local two-term expansion for the actual integral, with a real
second coefficient. The quantity b is bounded before division by λ.
This is the pending analytic input of lines 1778–1846. -/
def NormalizedExpansion (L k R C yPlus yMinus : ℝ) (φ A ψ₂ : ℝ → ℝ)
    (B : ℝ → ℂ) : Prop :=
  let lam := k * R
  let s := R * Real.sqrt lam
  ∃ (a b : ℝ) (q r : ℂ), |a| ≤ C ∧ |b| ≤ C ∧ ‖q‖ = 1 ∧
    a ^ 2 = criticalMass A ψ₂ yPlus yMinus ∧
    arcIntegral L k φ A B = (Real.sqrt (2 * Real.pi / lam) : ℂ) *
      (q * ((a : ℂ) + ((b / lam : ℝ) : ℂ) * Complex.I) + r) ∧
    ‖r‖ ≤ C * (morseWeight lam s / lam + 1 / k)

/-- Lemma 5.6 conditional on the normalized expansion for amplitudes
supported on one arc. The arclength parameter is extended periodically.
Identifying the two critical endpoints and proving the expansion with
uniform C for a given C₀ still require the geometric construction. -/
theorem finitephase {L k R C yPlus yMinus : ℝ} {φ A : ℝ → ℝ} {B : ℝ → ℂ}
    (hk : 1 ≤ k) (hR : 0 < R) (hl : 1 ≤ k * R) (hC : 0 ≤ C)
    (hφ : ContDiff ℝ 5 φ) (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 1 B)
    (hexp : NormalizedExpansion L k R C yPlus yMinus φ A
      (deriv (deriv (fun t => φ t / R))) B) :
    let lam := k * R
    let s := R * Real.sqrt lam
    let ψ₂ := deriv (deriv (fun t => φ t / R))
    IntervalIntegrable (fun y => wave (k * φ y) * ((A y : ℂ) + (k : ℂ)⁻¹ * B y)) volume 0 L ∧
    |‖arcIntegral L k φ A B‖ ^ 2 - 2 * Real.pi / lam * criticalMass A ψ₂ yPlus yMinus| ≤
      16 * Real.pi * C ^ 2 * (morseWeight lam s / lam ^ 2 + 1 / (k * lam)) := by
  obtain ⟨a, b, q, r, ha, hb, hq, hm, hi, hr⟩ := hexp
  have hl₀ := zero_lt_one.trans_le hl
  constructor
  · have hφ' := hφ.continuous
    have hA' := hA.continuous
    have hB' := hB.continuous
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop
  · exact finitephase_from_expansion hl hk (show 0 < R * Real.sqrt (k * R) by positivity)
      hC ha hb hq hm hi hr

#print axioms finitephase
#print axioms periodic_parts
#print axioms mukhometov_from_comparison
#print axioms plane_sobolev
#print axioms wave_unit
#print axioms gap_sq
#print axioms normalize_amplitudes
#print axioms gap_upper
#print axioms good_bound
#print axioms rest_deriv
#print axioms anchored_slice
#print axioms box_mono
#print axioms box_scale
#print axioms symmetric_poincare
#print axioms gap_continuous
#print axioms energy_continuous
#print axioms slope_bounds
#print axioms clip_integrals
#print axioms phase_power
#print axioms phase_dichotomy
#print axioms phase_substitution
#print axioms jacobi_difference
#print axioms small_scale_envelope
#print axioms large_scale_envelope
#print axioms real_imaginary_cancellation
#print axioms morse_error
#print axioms partition_correlation
#print axioms oriented_kernel
#print axioms radial_integrals
#print axioms stationary_from_forms
#print axioms test_normal_from_error
#print axioms box_add
#print axioms box_square_split
#print axioms phaseband
#print axioms clipped_H1
#print axioms large_H1
#print axioms phase_to_medium
#print axioms morse_weight_bounds
#print axioms finitephase_from_expansion

end Helmholtz.Simple
end
