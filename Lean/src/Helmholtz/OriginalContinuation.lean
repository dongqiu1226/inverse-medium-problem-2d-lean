import Helmholtz.Herglotz
import Helmholtz.ScatteringPhysical
import Helmholtz.ProfileIdentity

/-!
Proposition 3.3, lines 673–733. Derivation of the measured bilinear estimate
for the *same* two media and forward map as in the measured norm. The angular
densities have probability Haar measure, while both coordinates of the
far-field error have unnormalised arc length measure. Reflection acts only
on the first synthesis. No positive lower bound on the data error is used.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Real ComplexConjugate
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Acoustic
open Helmholtz.ScatteringPhysical Helmholtz.Continuation.GrafDensity

namespace Helmholtz.Continuation.Original

local instance anglePeriod : Fact (0 < 2 * π) := ⟨by positivity⟩

abbrev arc : Measure ℝ := volume.restrict (Ioc 0 (2 * π))

/-- Paper 161–165, 508–512. C. The half-open interval in Data is Ico,
whereas the quotient integration lemma uses Ioc. -/
theorem pair_measure : arcPair = arc.prod arc := by
  have h : angles =ᵐ[(volume : Measure ℝ)] Ioc 0 (2 * π) := by
    have ne (r : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ r := by
      rw [ae_iff]
      simp
    filter_upwards [ne 0, ne (2 * π)] with x hx hy
    apply propext
    change 0 ≤ x ∧ x < 2 * π ↔ 0 < x ∧ x ≤ 2 * π
    exact ⟨fun z => ⟨lt_of_le_of_ne z.1 (Ne.symm hx), z.2.le⟩,
      fun z => ⟨z.1.le, lt_of_le_of_ne z.2 hy⟩⟩
  rw [arcPair, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_congr_set h]
  <;> rfl

def pull (g : Density) (s t : ℝ) := g ((t : Angle) + (s : Angle))

/-- Paper 508–512, 699–702. C. Squared mass of either the original or
the antipodally shifted density after lifting it to a full period. -/
theorem pull_mass (g : Density) (s : ℝ) :
    MemLp (pull g s) 2 arc ∧ (∫ t, ‖pull g s t‖ ^ 2 ∂arc) = (2 * π) * ‖g‖ ^ 2 := by
  have hmk : MeasurePreserving (fun t : ℝ => (t : Angle)) arc volume := by
    simpa only [zero_add] using AddCircle.measurePreserving_mk (2 * π) 0
  have hrot := measurePreserving_add_right (volume : Measure Angle) (s : Angle)
  refine ⟨(Lp.memLp g).of_haarAddCircle.comp_measurePreserving (hrot.comp hmk), ?_⟩
  have hq := AddCircle.integral_preimage (2 * π) 0
    (fun t : Angle => ‖g (t + (s : Angle))‖ ^ 2)
  simp only [zero_add] at hq
  refine hq.trans ?_
  rw [integral_add_right_eq_self (fun t : Angle => ‖g t‖ ^ 2)]
  have hmass : ‖g‖ ^ 2 = ∫ t, ‖g t‖ ^ 2 ∂σ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) g g
  rw [hmass]
  erw [AddCircle.integral_haarAddCircle, smul_eq_mul]
  exact (mul_inv_cancel_left₀ (by positivity : 2 * π ≠ 0) _).symm

/-- Paper 508–512, 702. C. Conjugate the *test* tensor to realise the
bilinear transpose using the antilinear first argument of the L² inner product. -/
theorem test_tensor (g h : Density) :
    ∃ T : Pattern, (∀ᵐ z ∂arcPair, conj (T z) = pull g π z.1 * pull h 0 z.2) ∧
      ‖T‖ = (2 * π) * ‖g‖ * ‖h‖ := by
  let u := fun z : ℝ × ℝ => conj (pull g π z.1 * pull h 0 z.2)
  obtain ⟨hg, mg⟩ := pull_mass g π
  obtain ⟨hh, mh⟩ := pull_mass h 0
  have hu : MemLp u 2 arcPair := by
    rw [pair_measure]
    have ha : AEStronglyMeasurable u (arc.prod arc) :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        (hg.aestronglyMeasurable.comp_fst.mul hh.aestronglyMeasurable.comp_snd)
    rw [memLp_two_iff_integrable_sq_norm ha]
    simp only [u, Complex.norm_conj, norm_mul, mul_pow]
    exact hg.norm.integrable_sq.mul_prod hh.norm.integrable_sq
  let T := hu.toLp u
  have he : (T : ℝ × ℝ → ℂ) =ᵐ[arcPair] u := hu.coeFn_toLp
  refine ⟨T, ?_, ?_⟩
  · filter_upwards [he] with z hz
    simp [hz, u]
  · have hsq : ‖T‖ ^ 2 = ((2 * π) * ‖g‖ * ‖h‖) ^ 2 := by
      have hmass : ‖T‖ ^ 2 = ∫ z, ‖T z‖ ^ 2 ∂arcPair := by
        simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) T T
      have hrep : (∫ z, ‖T z‖ ^ 2 ∂arcPair) =
          (∫ z, ‖pull g π z.1‖ ^ 2 * ‖pull h 0 z.2‖ ^ 2 ∂arcPair) := by
        apply integral_congr_ae
        filter_upwards [he] with z hz
        rw [hz]
        simp only [u, Complex.norm_conj, norm_mul, mul_pow]
      rw [hmass, hrep, pair_measure,
        integral_prod_mul (fun t => ‖pull g π t‖ ^ 2) (fun d => ‖pull h 0 d‖ ^ 2), mg, mh]
      ring
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg T) (by positivity)).mp hsq.le)
      ((sq_le_sq₀ (by positivity) (norm_nonneg T)).mp hsq.ge)

/-- Paper 484–510, 699–702. C. Pointwise far-field subtraction followed
by passage to a.e. representatives. No auxiliary HS kernel is assumed. -/
theorem measured_kernel {k : ℝ} {a b : Medium} (F : Forward)
    {v w : ℝ → Helmholtz.Data.Plane → ℂ} {G : Helmholtz.Data.Plane → Helmholtz.Data.Plane → ℂ}
    (sym : ∀ x y, G x y = G y x)
    (hv : VolumeSolution k a v G) (hw : VolumeSolution k b w G)
    (hi : KernelFinite k a b v w G)
    (ha : represents k v (F a k)) (hb : represents k w (F b k)) :
    ∀ᵐ z ∂arcPair, (F a k - F b k) z =
      coeff k * productKernel k v w (mediumDifference a b) z := by
  obtain ⟨p, hp, ep⟩ := ha
  obtain ⟨q, hq, eq⟩ := hb
  filter_upwards [ep, eq, Lp.coeFn_sub (F a k) (F b k)] with z h₁ h₂ h₃
  rw [h₃, Pi.sub_apply, ← h₁, ← h₂]
  exact congrFun (coefficient_unique (subtract_expansions (hp z.2) (hq z.2))
    (difference_from_volume sym hv hw hi z.2)) z.1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Paper 687–695, 702. C. Move the physical product into the same
complex chart as the zero-frequency pairing. -/
theorem product_in_chart (a b : Medium) (k : ℝ) (v w : ℝ → Helmholtz.Data.Plane → ℂ)
    (A B : ℝ → X) (ev : X → ℂ → ℂ) (P : X →L[ℂ] X →L[ℂ] ℂ)
    (reprP : ∀ u v, P u v = ∫ x in Metric.ball (0 : ℂ) 1,
      diskContrast a b x * ev u x * ev v x)
    (left : ∀ t, SameDisk (ev (A t)) (fun x => field k v t (chart.symm x)))
    (right : ∀ t, SameDisk (ev (B t)) (fun x => field k w t (chart.symm x)))
    (t d : ℝ) :
    productKernel k v w (mediumDifference a b) (t,d) = P (A (t+π)) (B d) := by
  let f := integrand k v w (mediumDifference a b) (t,d)
  have h₁ : (∫ x in Metric.ball (0 : Helmholtz.Data.Plane) 1, f x) = ∫ x, f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hn : 1 ≤ ‖x‖ := by
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx
    simp [f, integrand, mediumDifference, a.exterior _ hn, b.exterior _ hn]
  have h₂ : (∫ z in Metric.ball (0 : ℂ) 1, f (chart.symm z)) = ∫ z, f (chart.symm z) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have h : mediumDifference a b (chart.symm z) = 0 := zero_off_disk a b hz
    simp [f, integrand, h]
  rw [productKernel, reprP]
  refine h₁.trans ((MeasureTheory.integral_comp chart.symm f).symm.trans (h₂.symm.trans ?_))
  apply integral_congr_ae
  filter_upwards [left (t + π), right d] with z hl hr
  rw [hl, hr]
  <;> rfl

variable [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]

def synthesise (s : ℝ) (A : ℝ → X) (g : Density) :=
  (((2 * π : ℝ) : ℂ)⁻¹) • ∫ t, pull g s t • A (t + s) ∂arc

/-- Paper 508–512, 699–702. C. Fubini and linearity in the two
unconjugated slots. Integrability of the angular pairing follows from
the actual L² data and the tensor test. -/
theorem synthesised_identity
    (P : X →L[ℂ] X →L[ℂ] ℂ) (A B : ℝ → X) (D : Pattern)
    (g h : Density) (k : ℝ)
    (hA : Integrable (fun t => pull g π t • A (t+π)) arc)
    (hB : Integrable (fun d => pull h 0 d • B (d+0)) arc)
    (hd : ∀ᵐ z ∂arcPair, D z = coeff k * P (A (z.1 + π)) (B z.2)) :
    ∃ T : Pattern, ‖T‖ = (2 * π) * ‖g‖ * ‖h‖ ∧
      inner ℂ T D = ((↑(2 * π : ℝ) : ℂ)^2 * coeff k) *
        P (synthesise π A g) (synthesise 0 B h) := by
  obtain ⟨T,hT,ht⟩ := test_tensor g h
  refine ⟨T,ht,?_⟩
  let l := fun t => pull g π t • A (t + π)
  let r := fun d => pull h 0 d • B (d + 0)
  let f := fun z : ℝ × ℝ => coeff k * P (l z.1) (r z.2)
  have hpair : (fun z => inner ℂ (T z) (D z)) =ᵐ[arcPair] f := by
    filter_upwards [hT, hd] with z hu hz
    rw [RCLike.inner_apply', hu, hz]
    simp only [f, l, r, add_zero, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hi : Integrable f arcPair := (L2.integrable_inner (𝕜 := ℂ) T D).congr hpair
  rw [L2.inner_def, integral_congr_ae hpair]
  rw [pair_measure] at hi
  have hf : (∫ z, f z ∂arcPair) = coeff k * P (∫ t, l t ∂arc) (∫ d, r d ∂arc) := by
    rw [pair_measure, integral_prod f hi, ← ContinuousLinearMap.flip_apply,
      ← (P.flip (∫ d, r d ∂arc)).integral_comp_comm (show Integrable l arc from hA),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [ContinuousLinearMap.flip_apply,
      ← (P (l t)).integral_comp_comm (show Integrable r arc from hB), ← integral_const_mul]
    <;> rfl
  rw [hf]
  simp only [synthesise, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, l, r]
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp
  <;> ring

def dataCost (k₀ : ℝ) : ℝ := ((2 * π) * ‖coeff k₀‖)⁻¹

/-- Paper 508–512, 702. C. Uniform estimate for the full continuous
frequency band. The gain is fixed at the lower cutoff before k, g, h. -/
theorem pairing_estimate
    (P : X →L[ℂ] X →L[ℂ] ℂ) (A B : ℝ → X) (D : Pattern)
    (g h : Density) {k₀ k : ℝ} (h₀ : 0 < k₀) (hk : k₀ ≤ k)
    (hA : Integrable (fun t => pull g π t • A (t+π)) arc)
    (hB : Integrable (fun d => pull h 0 d • B (d+0)) arc)
    (hd : ∀ᵐ z ∂arcPair, D z = coeff k * P (A (z.1 + π)) (B z.2)) :
    ‖P (synthesise π A g) (synthesise 0 B h)‖ ≤ dataCost k₀ * ‖D‖ * ‖g‖ * ‖h‖ := by
  have hpos : 0 < ‖coeff k₀‖ := by
    have he := coeff_sq h₀.le
    have hsq : 0 < ‖coeff k₀‖ ^ 2 := by rw [he]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (by intro h; rw [← h] at hsq; norm_num at hsq)
  have hmono : ‖coeff k₀‖ ≤ ‖coeff k‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [coeff_sq h₀.le, coeff_sq (h₀.le.trans hk)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀.le hk 3) (by positivity)
  obtain ⟨T, ht, he⟩ := synthesised_identity P A B D g h k hA hB hd
  have hcs := norm_inner_le_norm (𝕜 := ℂ) T D
  rw [he, ht, norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg (by positivity : 0 ≤ 2*π)] at hcs
  apply le_of_mul_le_mul_left _ (show 0 < (2*π)^2 * ‖coeff k₀‖ by positivity)
  calc
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmono (sq_nonneg (2 * π))) (norm_nonneg _)).trans hcs
    _ = _ := by
      unfold dataCost
      field_simp
      <;> ring

/-- Paper Proposition 3.3, lines 673–733. C. The measured estimate used
in fourier_ball_from_fields is now derived from the volume solutions,
the common Green kernel and the two physical far-field expansions.
The H² pairing bound and the branches of Lemmas 3.1–3.2 remain explicit. -/
theorem fourier_ball_from_volume
    (a b : Medium) (F : Forward)
    (ev : X → ℂ → ℂ) (P : X →L[ℂ] X →L[ℂ] ℂ)
    (L R : ℝ → ℝ → X) (U V : ℂ → ℂ → X)
    {α K₀ K Y A B D T δ : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hk₀ : 0 < K₀) (hk : K₀ ≤ K)
    (hy : 0 ≤ Y) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (ht : 0 ≤ T) (hδ : 0 < δ)
    (hE : IntegrableOn (mismatch F a b) (Icc (α*K) K))
    (left : Branch U (fun t => synthesise π (L t)) α K A B T δ)
    (right : Branch V (fun t => synthesise 0 (R t)) α K A B T δ)
    (hu : ∀ ξ, SameDisk (ev (U ξ 0)) (H₁ ξ))
    (hv : ∀ ξ, SameDisk (ev (V ξ 0)) (H₂ ξ))
    (reprP : ∀ u v, P u v = ∫ x in Metric.ball (0 : ℂ) 1,
      diskContrast a b x * ev u x * ev v x)
    (dual : ∀ u v, ‖P u v‖ ≤ D * Y * ‖u‖ * ‖v‖)
    (hL : ∀ k ∈ Icc (α*K) K, ∀ g, Integrable (fun t => pull g π t • L k (t+π)) arc)
    (hR : ∀ k ∈ Icc (α*K) K, ∀ g, Integrable (fun d => pull g 0 d • R k (d+0)) arc)
    (solutions : ∀ k ∈ Icc (α*K) K, ∃ (v w : ℝ → Helmholtz.Data.Plane → ℂ) (G : Helmholtz.Data.Plane → Helmholtz.Data.Plane → ℂ),
      (∀ x y, G x y = G y x) ∧ VolumeSolution k a v G ∧ VolumeSolution k b w G ∧
      KernelFinite k a b v w G ∧ represents k v (F a k) ∧ represents k w (F b k) ∧
      (∀ t, SameDisk (ev (L k t)) (fun x => field k v t (chart.symm x))) ∧
      (∀ t, SameDisk (ev (R k t)) (fun x => field k w t (chart.symm x)))) :
    FourierBallBound (halfBall (mediumProfile a b)) K (bandMean (mismatch F a b) (α*K) K) Y
      (onset K₀ (profileRate T B))
      (ballCost (profileCost A B (max D (dataCost (α*K₀))) δ)
        (dataRate (weightRate α) (δ/2) (profileRate T B))) (1/16) := by
  rw [← disk_profile]
  refine fourier_ball_from_fields (diskContrast a b) ev P hα hα' hk₀ hk hy ha hb
    (hd.trans (le_max_left _ _)) ht hδ (disk_integrable a b) hE
    (mismatch_nonneg F a b) left right hu hv reprP ?_ ?_
  · intro u v
    exact (dual u v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hy) (norm_nonneg _)) (norm_nonneg _))
  · intro k hband g h
    obtain ⟨v,w,G,sym,hv₁,hw₁,hi,hr₁,hr₂,hl,hr⟩ := solutions k hband
    have hdata : ∀ᵐ z ∂arcPair, (F a k - F b k) z =
        coeff k * P (L k (z.1+π)) (R k z.2) := by
      filter_upwards [measured_kernel F sym hv₁ hw₁ hi hr₁ hr₂] with z hz
      rw [hz, product_in_chart a b k v w (L k) (R k) ev P reprP hl hr]
    have hlow := (mul_le_mul_of_nonneg_left hk hα.le).trans hband.1
    exact (pairing_estimate P (L k) (R k) (F a k - F b k) g h (mul_pos hα hk₀)
      hlow (hL k hband g) (hR k hband h) hdata).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _))
          (norm_nonneg _))

#print axioms pair_measure
#print axioms pull_mass
#print axioms test_tensor
#print axioms measured_kernel
#print axioms product_in_chart
#print axioms synthesised_identity
#print axioms pairing_estimate
#print axioms fourier_ball_from_volume
end Helmholtz.Continuation.Original
end
