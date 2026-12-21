import Mathlib
import Helmholtz.EntireGraf
import Helmholtz.GrafResolvent

/-!
# Wave test functions in Lemma 3.1

We use a Bochner L² space in time. The data needed for the remaining
spatial problem are Green's identity, Poincaré, the high-frequency
resolvent on each Fourier slice and the time-cutoff identities. The
terminal bound, the bound for time slicing, and the two exponential
test pairings are derived here.
-/

noncomputable section
namespace Helmholtz.Continuation
open MeasureTheory FourierTransform

variable {X U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

/-- For the Fourier slice v, let A = P v. The frequency w is nonnegative.
In Mathlib's convention it is 2π times the absolute Fourier variable. -/
theorem green_energy {v A f : X} {w g : ℝ}
    (hA : (inner ℂ v A).re = g^2)
    (hf : f = A - ((w^2 : ℝ) : ℂ) • v) :
    g^2 ≤ ‖f‖*‖v‖ + (w*‖v‖)^2 := by
  have h : (inner ℂ v f).re ≤ ‖v‖*‖f‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have heq : (inner ℂ v f).re = g^2 - w^2 * ‖v‖^2 := by
    rw [hf, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (inner ℂ v A - ((w^2 : ℝ) : ℂ) * (↑‖v‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re, hA]
  rw [heq] at h
  linarith only [h]

/-- A uniform all-frequency estimate is integrated in time frequency
and pulled back by the Hilbert-valued Plancherel theorem. -/
def resolventCost (P R : ℝ) := (2+P)*2*(P+R)+R

theorem time_resolvent (u : Lp (α := ℝ) U 2) (f : Lp (α := ℝ) X 2)
    {P R : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R)
    (modes : ∀ᵐ η ∂(volume : Measure ℝ),
      let w := 2 * Real.pi * |η|
      ∃ (v A : X) (g : ℝ), 0 ≤ g ∧
        (inner ℂ v A).re = g^2 ∧ (𝓕 f : Lp X 2 (volume : Measure ℝ)) η = A - ((w^2 : ℝ) : ℂ) • v ∧
        ‖v‖ ≤ P*g ∧ (1 < 2*w*P → w*‖v‖ ≤ R*‖(𝓕 f : Lp X 2 (volume : Measure ℝ)) η‖) ∧
        ‖(𝓕 u : Lp U 2 (volume : Measure ℝ)) η‖ ≤ g + (1+w)*‖v‖) :
    ‖u‖ ≤ resolventCost P R * ‖f‖ := by
  rw [← Lp.norm_fourier_eq u, ← Lp.norm_fourier_eq f]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [modes] with η hη
  obtain ⟨v, A, g, hg, ha, hf, hp, hr, hu⟩ := hη
  exact hu.trans (test_resolvent (norm_nonneg _) hg
    (by positivity : 0 ≤ 2 * Real.pi * |η|) (norm_nonneg _) hP hR
    (green_energy ha hf) hp hr)

/-- Terminal energy can be bounded using only the values on the
middle third of [−T,0]. Set r = √T. -/
theorem middle_third (u : Lp (α := ℝ) U 2) {r e Y : ℝ} (hr : 0 ≤ r)
    (lower : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Icc (-(2*r^2)/3) (-r^2/3) →
      e ≤ ‖u t‖ + r*Y) :
    r*e ≤ 2*‖u‖ + r^2*Y := by
  by_cases h : e ≤ r*Y
  · linarith only [mul_le_mul_of_nonneg_left h hr, norm_nonneg u]
  have he : 0 ≤ e-r*Y := sub_nonneg.mpr (le_of_not_ge h)
  let a := -(2*r^2)/3
  let b := -r^2/3
  let s := Set.Icc a b
  have hs : MeasurableSet s := measurableSet_Icc
  have hfin : volume s ≠ ⊤ := by unfold s; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  let c := indicatorConstLp 2 hs hfin (e-r*Y)
  have hcoe : ⇑c =ᵐ[volume] s.indicator (fun _ => e-r*Y) := indicatorConstLp_coeFn
  have hnorm : ‖c‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hcoe, lower] with t ht hl
    rw [ht]
    by_cases ht' : t ∈ s
    · rw [Set.indicator_of_mem ht', Real.norm_eq_abs, abs_of_nonneg he]
      exact sub_le_iff_le_add.mpr (hl ht')
    · rw [Set.indicator_of_notMem ht', norm_zero]
      exact norm_nonneg _
  have hab : a ≤ b := by unfold a b; linarith only [sq_nonneg r]
  have hvol : volume.real s = r^2/3 := by
    unfold s
    rw [Real.volume_real_Icc_of_le hab]
    unfold a b
    ring
  have hmass : ‖c‖ = (e-r*Y)*Real.sqrt (r^2/3) := by
    unfold c
    rw [norm_indicatorConstLp (by norm_num) (by simp), Real.norm_eq_abs, abs_of_nonneg he,
      hvol, Real.sqrt_eq_rpow]
    simp
  have hr' : r ≤ 2*Real.sqrt (r^2/3) := by
    apply (sq_le_sq₀ hr (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg r]
  linarith only [hmass, hnorm, mul_le_mul_of_nonneg_left hr' he]

#print axioms green_energy
#print axioms time_resolvent
#print axioms middle_third

/-- The cut-off wave, forcing and commutators for a single test.
E bounds the L² time norm of the energy. The hypotheses are the
energy variation, the commutator bounds, and the spatial identities
on each Fourier slice. -/
structure WaveCutoff (X U : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    (r P R B₁ B₂ Y J : ℝ) where
  u : Lp (α := ℝ) U 2
  f : Lp (α := ℝ) X 2
  f₁ : ℝ
  f₂ : ℝ
  e : ℝ
  E : ℝ
  nonneg : 0 ≤ E
  endpoint : J ≤ e
  energy : E ≤ r*(e+r*Y)
  forcing : ‖f‖ ≤ Y + f₁ + f₂
  first : r^2*f₁ ≤ 2*B₁*E
  second : r^4*f₂ ≤ P*B₂*E
  middle : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Icc (-(2*r^2)/3) (-r^2/3) →
    e ≤ ‖u t‖ + r*Y
  modes : ∀ᵐ η ∂(volume : Measure ℝ),
    let w := 2 * Real.pi * |η|
    ∃ (v A : X) (g : ℝ), 0 ≤ g ∧
      (inner ℂ v A).re = g^2 ∧ (𝓕 f : Lp X 2 (volume : Measure ℝ)) η = A - ((w^2 : ℝ) : ℂ) • v ∧
      ‖v‖ ≤ P*g ∧ (1 < 2*w*P → w*‖v‖ ≤ R*‖(𝓕 f : Lp X 2 (volume : Measure ℝ)) η‖) ∧
      ‖(𝓕 u : Lp U 2 (volume : Measure ℝ)) η‖ ≤ g + (1+w)*‖v‖

def terminalCost (r P R B₁ B₂ : ℝ) :=
  4 * resolventCost P R * (1 + (2*B₁+P*B₂)) + 2*r

/-- The endpoint estimate with one choice of T = r², using the
coefficient-independent bounds for P, R and the two cutoff derivatives. -/
theorem WaveCutoff.terminal {r P R B₁ B₂ Y J : ℝ}
    (w : WaveCutoff X U r P R B₁ B₂ Y J)
    (hr : 1 ≤ r) (hP : 0 ≤ P) (hR : 0 ≤ R) (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂)
    (hY : 0 ≤ Y) (hJ : 0 ≤ J)
    (large : 4 * resolventCost P R * (2*B₁+P*B₂) ≤ r^2) :
    J ≤ terminalCost r P R B₁ B₂ * Y := by
  have hC : 0 ≤ resolventCost P R := by unfold resolventCost; positivity
  have hb : 0 ≤ 2*B₁+P*B₂ := by positivity
  have hmid := middle_third w.u (zero_le_one.trans hr) w.middle
  have htime := time_resolvent w.u w.f hP hR w.modes
  have hcut := cutoff_commutator hr w.nonneg hP h₁ h₂ w.energy w.forcing w.first w.second
  exact w.endpoint.trans (endpoint_energy hr (hJ.trans w.endpoint) hY hC hb
    large hmid htime hcut)

#print axioms WaveCutoff.terminal

section TimeSlices

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The space-time Hilbert vector is already a Bochner L² function.
The isometric conjugation is needed because the Riesz vector enters
the first (antilinear) slot of the inner product. -/
theorem time_slice_l1 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (p : Lp X 2 ν) (c : X → X)
    (hc : Continuous c) (hn : ∀ x, ‖c x‖ = ‖x‖) :
    Integrable (fun t => c (p t)) ν ∧
      (∫ t, ‖c (p t)‖ ∂ν) ≤ Real.sqrt (ν.real Set.univ) * ‖p‖ := by
  have hi : Integrable (fun t => c (p t)) ν := by
    apply ((Lp.memLp p).integrable (by norm_num)).mono
      (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable p))
    filter_upwards with t
    exact (hn _).le
  refine ⟨hi, ?_⟩
  let a := (Lp.memLp p).norm.toLp (fun t => ‖p t‖)
  have ha : ⇑a =ᵐ[ν] fun t => ‖p t‖ := (Lp.memLp p).norm.coeFn_toLp
  have hnorm : ‖a‖ ≤ ‖p‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ha] with t ht
    rw [ht, norm_norm]
  have hν : ν Set.univ ≠ ⊤ := measure_ne_top ν _
  let b := indicatorConstLp 2 MeasurableSet.univ hν (1 : ℝ)
  have hb : ‖b‖ = Real.sqrt (ν.real Set.univ) := by
    unfold b
    rw [norm_indicatorConstLp (by norm_num) (by simp), Real.sqrt_eq_rpow]
    simp
  have heq : (∫ t, ‖c (p t)‖ ∂ν) = inner ℝ b a := by
    unfold b
    rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ]
    apply integral_congr_ae
    filter_upwards [ha] with t ht
    exact (hn _).trans ht.symm
  rw [heq, ← hb]
  exact (real_inner_le_norm b a).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))

/-- Compute the transposition integral from the actual exponential
test function, for all p rather than only for a chosen Riesz vector. -/
theorem exponential_test (p w : Lp X 2 μ) (c : X → X) (a b : X) (z : ℂ)
    {T : ℝ} (ht : ∀ᵐ t ∂μ, |t| ≤ T)
    (hc : Continuous c) (hn : ∀ x, ‖c x‖ = ‖x‖)
    (flip : ∀ x y, inner ℂ x (c y) = inner ℂ y (c x))
    (hw : ∀ᵐ t ∂μ, w t = timeKernel z t • (c a + (Complex.I*z)^2 • c b)) :
    inner ℂ p w =
      inner ℂ a (timeTransform μ (fun t => c (p t)) z) +
      (Complex.I*z)^2 * inner ℂ b (timeTransform μ (fun t => c (p t)) z) := by
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  have hi := (time_slice_l1 p c hc hn).1
  have hi' : Integrable (fun t => timeKernel z t • c (p t)) μ := by
    have hm : Continuous (timeKernel z) := by unfold timeKernel; fun_prop
    apply (hi.norm.const_mul (Real.exp (T * |z.im|))).mono'
      (hm.aestronglyMeasurable.smul hi.aestronglyMeasurable)
    filter_upwards [ht] with t h
    change ‖timeKernel z t • c (p t)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (kernel_growth h z) (norm_nonneg _)
  rw [L2.inner_def, timeTransform, ← integral_inner hi' a, ← integral_inner hi' b,
    ← integral_const_mul, ← integral_add (hi'.const_inner a) ((hi'.const_inner b).const_mul _)]
  apply integral_congr_ae
  filter_upwards [hw] with t h
  rw [h, inner_smul_right, inner_add_right, inner_smul_right, flip (p t) a,
    flip (p t) b, inner_smul_right, inner_smul_right]
  ring

#print axioms time_slice_l1
#print axioms exponential_test

/-- Lemma 3.1 with the space-time norm and exponential tests realized.
The remaining hypotheses specify spatial distribution pairings, the
cutoff calculation and the interior elliptic lifting. In particular the
endpoint estimate and the source equation for V are no longer inputs. -/
theorem entire_solution_l2 {D Z Q R : Type*} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    (W : D →ₗ[ℂ] Lp X 2 μ) (J : D →ₗ[ℂ] X) (H : X) (c : X → X)
    (A : X →ₗ[ℂ] Q) (N : X →L[ℂ] X) (ι : X →ₗ[ℂ] Q)
    (restrict : X →ₗ[ℂ] R) (A₆ N₆ : Z →ₗ[ℂ] R) (L : (X × X) →L[ℂ] Z)
    {r P R₀ B₁ B₂ B E : ℝ}
    (hr : 1 ≤ r) (hP : 0 ≤ P) (hR : 0 ≤ R₀) (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂)
    (hb : 0 ≤ B) (he : 0 ≤ E)
    (large : 4 * resolventCost P R₀ * (2*B₁+P*B₂) ≤ r^2)
    (support : ∀ᵐ t ∂μ, |t| ≤ r^2)
    (hc : Continuous c) (hn : ∀ x, ‖c x‖ = ‖x‖)
    (flip : ∀ x y, inner ℂ x (c y) = inner ℂ y (c x))
    (invol : Function.Involutive c)
    (harmonic : A H = 0)
    (cutoff : ∀ φ, Nonempty (WaveCutoff X U r P R₀ B₁ B₂ ‖W φ‖ ‖J φ‖))
    (tests : Set (Q →ₗ[ℂ] ℂ))
    (separate : ∀ x y : Q, (∀ ψ ∈ tests, ψ x = ψ y) → x = y)
    (expTest : ∀ (z : ℂ) (ψ : Q →ₗ[ℂ] ℂ), ψ ∈ tests →
      ∃ (φ : D) (a b : X),
        (∀ x, ψ (A x) = inner ℂ a x) ∧ (∀ x, ψ (ι (N x)) = inner ℂ b x) ∧
        (∀ᵐ t ∂μ, (W φ) t = timeKernel z t • (c a + (Complex.I*z)^2 • c b)) ∧
        J φ = (Complex.I*z) • c b)
    (coefficient : ∀ x, ‖N x‖ ≤ B * ‖x‖)
    (interior : ∀ x y, A x = ι y →
      A₆ (L (x,y)) = restrict y ∧ N₆ (L (x,y)) = restrict (N x) ∧
      ‖L (x,y)‖ ≤ E * (‖x‖ + ‖y‖)) :
    ∃ u : ℂ → Z, Differentiable ℂ u ∧ u 0 = L (H,0) ∧
      (∀ z : ℂ, A₆ (u z) - z ^ 2 • N₆ (u z) = 0) ∧
      ∀ z : ℂ, ‖u z‖ ≤ E * (1+B) *
        (1 + Real.sqrt (μ.real Set.univ) * terminalCost r P R₀ B₁ B₂) *
        (1+‖z‖)^3 * Real.exp (r^2 * |z.im|) * ‖H‖ := by
  have hC : 0 ≤ terminalCost r P R₀ B₁ B₂ := by
    have hr₀ := zero_le_one.trans hr
    unfold terminalCost resolventCost
    positivity
  refine entire_solution W J H (c H) (fun p t => c (p t)) A N ι restrict A₆ N₆ L μ
    (sq_nonneg r) support hC (Real.sqrt_nonneg _) hb he harmonic (hn _).le
    ?_ (fun p => time_slice_l1 p c hc hn) ?_ coefficient interior
  · intro φ
    obtain ⟨w⟩ := cutoff φ
    exact w.terminal hr hP hR h₁ h₂ (norm_nonneg _) (norm_nonneg _) large
  · intro p hp z
    apply separate
    intro ψ hψ
    obtain ⟨φ, a, b, hA, hN, hW, hJ⟩ := expTest z ψ hψ
    have h := hp φ
    rw [exponential_test p (W φ) c a b z support hc hn flip hW, hJ, inner_smul_right,
      flip (c H) b, invol H, mul_pow, Complex.I_sq, neg_one_mul,
      neg_mul, ← sub_eq_add_neg] at h
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hA, hN, hN]
    exact h

#print axioms entire_solution_l2
end TimeSlices
end Helmholtz.Continuation
end
