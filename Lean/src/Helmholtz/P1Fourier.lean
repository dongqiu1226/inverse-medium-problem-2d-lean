import Helmholtz.P1Tail

/-! Lemma 4.7 lines 1163–1174, C. Use the Mathlib Fourier derivative
estimate on the spatial multiplier, then the convolution theorem of
P1Tail. The Fourier variable uses Mathlib's cycles-per-length convention.
All cutoff radii below are expressed in the same units. -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Short Helmholtz.P1Tail
open scoped FourierTransform SchwartzMap
namespace Helmholtz.P1Fourier

def factor (N : ℕ) : ℝ := 2^N * ((N:ℝ)+1)

/-- Mathlib's derivative estimate at k=0. -/
theorem momentum (a : 𝓢(Plane,ℂ)) (N : ℕ) (D : ℝ)
    (hD : ∀ j ≤ N, (∫ y, ‖iteratedFDeriv ℝ j a y‖) ≤ D) (x : Plane) :
    ‖x‖^N * ‖𝓕 a x‖ ≤ factor N * D := by
  have hp := Real.pow_mul_norm_iteratedFDeriv_fourier_le (a.smooth ⊤)
    (fun k n _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv _ a k n)
    (k:=0) (n:=N) le_top le_top x
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero,
    mul_zero, zero_add] at hp
  refine hp.trans ?_
  let I := Finset.range (0+1) ×ˢ Finset.range (N+1)
  have hsum : (∑ p ∈ I, ∫ y, ‖y‖^p.1 * ‖iteratedFDeriv ℝ p.2 a y‖) ≤ ∑ _p ∈ I, D := by
    apply Finset.sum_le_sum
    intro p hm
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hm
    have hz : p.1 = 0 := by simpa using hp
    simp only [hz,pow_zero,one_mul]
    exact hD p.2 (Nat.le_of_lt_succ (Finset.mem_range.mp hq))
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (2:ℝ)^N)).trans ?_
  simp [I, factor, mul_assoc]

/-- A spatial L¹ budget through N derivatives gives the pointwise
estimate with a constant depending only on that order. -/
theorem spatial_to_fourier (a : 𝓢(Plane,ℂ)) (N : ℕ) (D : ℝ) (hd : 0 ≤ D)
    (hD : ∀ j ≤ N, (∫ y, ‖iteratedFDeriv ℝ j a y‖) ≤ D) (x : Plane) :
    ‖𝓕 a x‖ ≤ (2^N * factor N) * D * (1+‖x‖)^(-(N:ℝ)) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  have h : (1+‖x‖)^N * ‖𝓕 a x‖ ≤ 2^N * (factor N * D) := by
    rcases le_total 1 ‖x‖ with hx | hx
    · have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖x‖)
        (show 1+‖x‖ ≤ 2*‖x‖ by linarith) N
      rw [mul_pow] at hp
      refine (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (momentum a N D hD x) (by positivity)
    · have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖x‖)
        (show 1+‖x‖ ≤ 2 by linarith) N
      have h0 := momentum a 0 D (fun j hj => hD j (hj.trans (Nat.zero_le N))) x
      simp [factor] at h0
      have hn : 1 ≤ factor N := by
        unfold factor
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (le_add_of_nonneg_left (by positivity))
      exact mul_le_mul hp (h0.trans (le_mul_of_one_le_left hd hn))
        (norm_nonneg _) (by positivity)
  rwa [mul_comm ‖𝓕 a x‖, mul_assoc ((2:ℝ)^N)]

/-- The order of integration by parts is chosen after the requested
gain. Fourier coefficients of the spatial multiplier are not inputs. -/
theorem rapid_product {ε δ h A B L : ℝ} (hd : 0 < δ) (hh : 0 < h) (m : ℕ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (a : 𝓢(Plane,ℂ)) {g : Plane → ℂ} (hg : Integrable g)
    (hs : ∀ y, g y ≠ 0 → ‖y‖ ≤ 2*ε/h)
    (hsize : (∫ y, ‖g y‖) ≤ B*h⁻¹*L)
    (hder : ∀ j ≤ 40*(m+4), (∫ y, ‖iteratedFDeriv ℝ j a y‖) ≤
      A*h^(-(39/40:ℝ)*(40*((m:ℝ)+4)))) :
    let N := 40*(m+4)
    (∫ x in exterior ((2*ε+δ)/h), ‖conv g (𝓕 a : 𝓢(Plane,ℂ)) x‖) ≤
      ((2^N * factor N * A) * B * δ^(3-40*((m:ℝ)+4)) * massZ) * h^m * L := by
  intro N
  refine rapid hd hh m (by unfold factor; positivity) hb hl hg (𝓕 a).integrable hs hsize ?_
  intro x
  have hp := spatial_to_fourier a N _ (by positivity : 0 ≤
    A*h^(-(39/40:ℝ)*(40*((m:ℝ)+4)))) hder x
  dsimp only
  rw [show 40*((m:ℝ)+4) = (N:ℝ) by simp [N]] at hp ⊢
  simpa only [mul_assoc] using hp

#print axioms rapid_product
/-- The spatial derivative budget is automatic from a compact support
and uniform pointwise symbol estimates. -/
theorem compact_budget {K : Set Plane} (hk : IsCompact K) (a : 𝓢(Plane,ℂ))
    (hs : tsupport (a : Plane → ℂ) ⊆ K) (j : ℕ) {D : ℝ}
    (h : ∀ y ∈ K, ‖iteratedFDeriv ℝ j a y‖ ≤ D) :
    (∫ y, ‖iteratedFDeriv ℝ j a y‖) ≤ volume.real K * D := by
  have hi : Integrable (fun y => ‖iteratedFDeriv ℝ j a y‖) := by
    simpa using (SchwartzMap.integrable_pow_mul_iteratedFDeriv volume a 0 j)
  have hI : Integrable (K.indicator (fun _ => D)) :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  calc
    _ ≤ ∫ y, K.indicator (fun _ => D) y := by
      refine integral_mono hi hI ?_
      intro y
      by_cases hy : y ∈ K
      · simpa only [Set.indicator_of_mem hy] using h y hy
      · have hz : iteratedFDeriv ℝ j a y = 0 := by
          by_contra hn
          exact hy (hs (support_iteratedFDeriv_subset j hn))
        simp [Set.indicator_of_notMem hy,hz]
    _ = _ := by rw [integral_indicator hk.measurableSet, setIntegral_const, smul_eq_mul]

/-- The measured test uses a pointwise product in space. No regularity
or pointwise inversion of the low frequency spectrum g is required. -/
theorem physical_product {a g : Plane → ℂ} (ha : Integrable a) (hg : Integrable g) :
    𝓕 (fun z => a z * 𝓕⁻ g z) = conv g (𝓕 a) := by
  funext ξ
  let W := fun z y : Plane =>
    Real.fourierChar (-inner ℝ z ξ) • (a z * (Real.fourierChar (inner ℝ y z) • g y))
  have hi : Integrable (Function.uncurry W) ((volume : Measure Plane).prod volume) := by
    have hm := ha.norm.mul_prod hg.norm
    refine hm.mono' ?_ ?_
    · have h₁ : Continuous (fun p : Plane × Plane => Real.fourierChar (-inner ℝ p.1 ξ)) :=
        Real.continuous_fourierChar.comp (by fun_prop)
      have h₂ : Continuous (fun p : Plane × Plane => Real.fourierChar (inner ℝ p.2 p.1)) :=
        Real.continuous_fourierChar.comp (by fun_prop)
      exact h₁.aestronglyMeasurable.smul
        (ha.aestronglyMeasurable.comp_fst.mul (h₂.aestronglyMeasurable.smul
          hg.aestronglyMeasurable.comp_snd))
    · filter_upwards with ⟨z,y⟩
      simp [Function.uncurry,W]
  calc
    _ = ∫ z, ∫ y, W z y := by
      simp_rw [W,Real.fourier_eq,Real.fourierInv_eq,Circle.smul_def,smul_eq_mul,
        integral_const_mul]
    _ = ∫ y, ∫ z, W z y := integral_integral_swap hi
    _ = _ := by
      unfold conv
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only [W]
      rw [inner_sub_right,neg_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,real_inner_comm y z]
      simp only [Circle.smul_def,smul_eq_mul,Circle.coe_mul]
      ring

/-- The spatial formulation of the low multiplier estimate. The
input A controls finitely many spatial derivatives on the common
compact set K. Only the support and L¹ budget of g are needed. -/
theorem low_multiplier {ε δ h A B L : ℝ} (hd : 0 < δ) (hh : 0 < h) (m : ℕ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L)
    {K : Set Plane} (hk : IsCompact K)
    (a : 𝓢(Plane,ℂ)) (hK : tsupport (a : Plane → ℂ) ⊆ K)
    {g : Plane → ℂ} (hg : Integrable g)
    (hs : ∀ y, g y ≠ 0 → ‖y‖ ≤ 2*ε/h)
    (hsize : (∫ y, ‖g y‖) ≤ B*h⁻¹*L)
    (hder : ∀ j ≤ 40*(m+4), ∀ y ∈ K, ‖iteratedFDeriv ℝ j a y‖ ≤
      A*h^(-(39/40:ℝ)*(40*((m:ℝ)+4)))) :
    let N := 40*(m+4)
    (∫ x in exterior ((2*ε+δ)/h), ‖𝓕 (fun z => a z * 𝓕⁻ g z) x‖) ≤
      ((2^N * factor N * (volume.real K * A)) * B * δ^(3-40*((m:ℝ)+4)) * massZ) *
        h^m * L := by
  rw [physical_product a.integrable hg]
  refine rapid_product hd hh m (mul_nonneg measureReal_nonneg ha) hb hl a hg hs hsize ?_
  intro j hj
  rw [mul_assoc]
  exact compact_budget hk a hK j (hder j hj)

#print axioms low_multiplier

#print axioms physical_product

#print axioms compact_budget
#print axioms momentum
#print axioms spatial_to_fourier
end Helmholtz.P1Fourier
end

