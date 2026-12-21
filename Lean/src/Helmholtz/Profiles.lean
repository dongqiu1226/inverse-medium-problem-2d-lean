import Mathlib
import Helmholtz.FourierBall
import Helmholtz.Data

/-!
# Product estimates and the high-band data

This module removes the separate circle and real-band assumptions from
the Fourier-ball deduction. It uses the two solution estimates, the
two approximations, the pairing norm and the measured-data estimate.
The resulting theorem specializes to α = 1/2 with the data norm
and interval of the main stability theorem.
-/

noncomputable section
namespace Helmholtz.Continuation

open MeasureTheory Filter Metric
open scoped ComplexConjugate

/-- Line 666 defines a continuous function on the plane for an
integrable contrast on the disk. -/
theorem continuous_angularFourier {q : ℂ → ℂ}
    (hq : IntegrableOn q (ball (0 : ℂ) 1)) : Continuous (angularFourier q) := by
  let w := fun ξ x : ℂ => Complex.exp (-Complex.I * ((conj ξ * x).re : ℂ))
  let μ := volume.restrict (ball (0 : ℂ) 1)
  have hi : Integrable q μ := hq
  have hm (ξ : ℂ) : AEStronglyMeasurable (fun x => w ξ x * q x) μ := by
    have hc : Continuous (w ξ) := by unfold w; fun_prop
    exact hc.aestronglyMeasurable.mul hi.aestronglyMeasurable
  have hb (ξ : ℂ) : ∀ᵐ x ∂μ, ‖w ξ x * q x‖ ≤ ‖q x‖ := by
    refine Eventually.of_forall fun x => ?_
    simp [w, norm_mul, Complex.norm_exp, Complex.mul_re]
  have hc : ∀ᵐ x ∂μ, Continuous fun ξ => w ξ x * q x := by
    refine Eventually.of_forall fun x => ?_
    unfold w
    fun_prop
  exact continuous_const.mul (continuous_of_dominated
    (F := fun ξ x => w ξ x * q x) hm hb hi.norm hc)

/-- The general average at α = 1/2 agrees with the norm used in the
main stability statement. -/
theorem mean_half (e : ℝ → ℝ) {K : ℝ} (hk : 0 < K) :
    bandMean e ((1/2) * K) K = Helmholtz.Data.mean e K := by
  unfold bandMean Helmholtz.Data.mean Helmholtz.Data.band
  rw [show (1/2 : ℝ) * K = K/2 by ring, show K - K/2 = K/2 by ring]
  field_simp <;> ring

/-- Common bound for the harmonic amplitudes. The disk volume is
incorporated into the constants of the solution estimates. -/
def amplitude (ξ : ℂ) := Real.exp (7 * ‖ξ‖ / 2)

theorem amplitude_sq (ξ : ℂ) : amplitude ξ * amplitude ξ = Real.exp (7 * ‖ξ‖) := by
  unfold amplitude
  rw [← Real.exp_add]
  congr 1
  ring

def realLoss (σ : ℝ) := (Nat.factorial 3 : ℝ) * Real.exp (σ / 2) / (σ / 2) ^ 3

theorem realLoss_nonneg {σ : ℝ} (hσ : 0 < σ) : 0 ≤ realLoss σ := by
  unfold realLoss
  positivity

/-- Line 701. Absorb a cubic factor, retaining half of the exponent. -/
theorem absorb_real_loss {σ t m : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) (hm : t ≤ m) :
    (1+t)^3 * Real.exp (-(σ*m)) ≤ realLoss σ * Real.exp (-(σ/2*m)) := by
  let d := σ / 2
  have hd : 0 < d := by unfold d; positivity
  have hp := Real.pow_div_factorial_le_exp (d * (1+t)) (show 0 ≤ d * (1+t) by positivity) 3
  have hfact : 0 < (Nat.factorial 3 : ℝ) := by norm_num [Nat.factorial]
  have hh : (1+t)^3 ≤ (Nat.factorial 3 : ℝ) / d^3 * Real.exp (d * (1+m)) := by
    have hx := hp.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) hd.le))
    rw [mul_pow, div_le_iff₀ hfact] at hx
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd _)]
    linarith only [hx]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(σ*m))).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, show d * (1+m) + -(σ*m) = d + -(d*m) by
        unfold d; ring, Real.exp_add]
      unfold d realLoss
      ring

/-- Constants shared by the circle and real-band estimates. -/
def profileCost (A B D σ : ℝ) :=
  D * A * A + D * B * B + D * B * (2*A+B) * realLoss σ

def profileRate (T B : ℝ) := 2 * (3+T) + 2 * B

theorem profile_constants {A B D T σ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (ht : 0 ≤ T) (hσ : 0 < σ) :
    0 ≤ profileCost A B D σ ∧ D*A*A ≤ profileCost A B D σ ∧
    D*B*B ≤ profileCost A B D σ ∧ D*B*(2*A+B)*realLoss σ ≤ profileCost A B D σ ∧
    0 ≤ profileRate T B ∧ 2 * (3+T) ≤ profileRate T B ∧ 2*B ≤ profileRate T B := by
  have h1 : 0 ≤ D*A*A := by positivity
  have h2 : 0 ≤ D*B*B := by positivity
  have h3 : 0 ≤ D*B*(2*A+B)*realLoss σ :=
    mul_nonneg (by positivity) (realLoss_nonneg hσ)
  unfold profileCost profileRate
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h1, h2, h3, ht, hb]

#print axioms continuous_angularFourier
#print axioms mean_half
#print axioms amplitude_sq
#print axioms realLoss_nonneg
#print axioms absorb_real_loss
#print axioms profile_constants

section Pairing

variable {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup G]

/-- A normed-space form of a single interior solution and its
approximation by superpositions of total fields, lines 573–635.
Map W is the local restriction of the total-field synthesis. -/
structure Branch (U : ℂ → ℂ → X) (W : ℝ → G → X) (α K A B T σ : ℝ) : Prop where
  entire : ∀ ξ, Differentiable ℂ (U ξ)
  growth : ∀ ξ z, ‖U ξ z‖ ≤ A * (1+‖z‖)^3 * Real.exp (T * |z.im|) * amplitude ξ
  approximate : ∀ (ξ : ℂ) (M : ℕ), 1 ≤ (M : ℝ) → 16 * K ≤ (M : ℝ) →
    ∀ t ∈ Set.Icc (α * K) K, ∃ g : G,
      ‖g‖ ≤ B * Real.exp (B * price K M) * amplitude ξ ∧
      ‖U ξ t - W t g‖ ≤ B * Real.exp (-(σ * M)) * amplitude ξ

theorem Branch.on_real {U : ℂ → ℂ → X} {W : ℝ → G → X} {α K A B T σ : ℝ}
    (h : Branch U W α K A B T σ) (ξ : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖U ξ t‖ ≤ A * (1+t)^3 * amplitude ξ := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, Complex.ofReal_im,
    abs_zero, mul_zero, Real.exp_zero, mul_one] using h.growth ξ t

theorem Branch.on_circle {U : ℂ → ℂ → X} {W : ℝ → G → X} {α K A B T σ : ℝ}
    (h : Branch U W α K A B T σ) (ha : 0 ≤ A) (ht : 0 ≤ T)
    (ξ z : ℂ) {n : ℝ} (hn : ‖z‖ = n) :
    ‖U ξ z‖ ≤ A * Real.exp ((3+T)*n) * amplitude ξ := by
  have hp : (1+‖z‖)^3 ≤ Real.exp (3 * n) := by
    have h1 : 1 + ‖z‖ ≤ Real.exp n := by linarith only [hn, Real.add_one_le_exp n]
    have h3 := pow_le_pow_left₀ (by positivity) h1 3
    rw [← Real.exp_nat_mul] at h3
    simpa using h3
  have him : T * |z.im| ≤ T * n :=
    mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans_eq hn) ht
  refine (h.growth ξ z).trans ?_
  rw [add_mul 3 T n, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hp ha) (Real.exp_le_exp.mpr him)
    (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le

/-- Lines 699–701. The two factors are replaced successively so that
only a single exponentially small approximation error is needed. -/
theorem replace_pair (P : X →L[ℂ] X →L[ℂ] ℂ) {D Y : ℝ}
    (hP : ∀ u v, ‖P u v‖ ≤ D * Y * ‖u‖ * ‖v‖)
    (u v a b : X) :
    ‖P u v‖ ≤ ‖P a b‖ + (D * Y * ‖u-a‖ * ‖v‖ + D * Y * ‖a‖ * ‖v-b‖) := by
  have hid : P u v = P a b + (P (u-a) v + P a (v-b)) := by
    rw [map_sub, ContinuousLinearMap.sub_apply, map_sub]
    abel
  have hx := (norm_add_le (P (u-a) v) (P a (v-b))).trans
    (add_le_add (hP _ _) (hP _ _))
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hx)

/-- The cost of replacing the first factor when its approximant is
used as the other factor in the second replacement. -/
theorem approximant_size {t m σ A B w : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hσ : 0 < σ) (hb : 0 ≤ B) (hw : 0 ≤ w) {u a : X}
    (hu : ‖u‖ ≤ A * (1+t)^3 * w)
    (hea : ‖u-a‖ ≤ B * Real.exp (-(σ*m)) * w) :
    ‖a‖ ≤ (A+B) * (1+t)^3 * w := by
  have h1 : Real.exp (-(σ*m)) ≤ (1+t)^3 := by
    have h2 : Real.exp (-(σ*m)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hσ.le hm))
    rw [Real.exp_zero] at h2
    exact h2.trans (one_le_pow₀ (le_add_of_nonneg_right ht))
  have h3 := hea.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hb) hw)
  have htri := norm_sub_le u (u-a)
  rw [sub_sub_cancel] at htri
  linarith only [htri, hu, h3]

/-- Circle bound in lines 693–698. -/
theorem pair_circle
    {u v : X} {A B C D T Y n : ℝ} (ξ : ℂ)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hy : 0 ≤ Y) (hn : 0 ≤ n)
    (hC : D*A*A ≤ C) (hB : 2*(3+T) ≤ B)
    (hu : ‖u‖ ≤ A * Real.exp ((3+T)*n) * amplitude ξ)
    (hv : ‖v‖ ≤ A * Real.exp ((3+T)*n) * amplitude ξ) :
    D * Y * ‖u‖ * ‖v‖ ≤ C * Real.exp (7 * ‖ξ‖) * Real.exp (B*n) * Y := by
  have hw : 0 ≤ amplitude ξ := (Real.exp_pos _).le
  have hc := (by positivity : 0 ≤ D*A*A).trans hC
  have hexp : Real.exp ((3+T)*n) * Real.exp ((3+T)*n) ≤ Real.exp (B*n) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hB hn]
  calc
    _ ≤ D * Y * (A * Real.exp ((3+T)*n) * amplitude ξ) *
        (A * Real.exp ((3+T)*n) * amplitude ξ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hv
        (norm_nonneg _) (by positivity)
    _ = D*A*A * (amplitude ξ * amplitude ξ) *
        (Real.exp ((3+T)*n) * Real.exp ((3+T)*n)) * Y := by ring
    _ ≤ _ := by
      rw [amplitude_sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) hexp
        (by positivity) (by positivity)) hy

#print axioms Branch.on_real
#print axioms Branch.on_circle
#print axioms replace_pair
#print axioms approximant_size
#print axioms pair_circle

/-- Lines 702–706. Apply the measured-data inequality to the two
synthesised fields and pay the product of their angular densities. -/
theorem pair_measured {g h : G} {B C D L p e : ℝ} (ξ : ℂ)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hC : D*B*B ≤ C) (hL : 2*B ≤ L)
    (hg : ‖g‖ ≤ B * Real.exp (B*p) * amplitude ξ)
    (hh : ‖h‖ ≤ B * Real.exp (B*p) * amplitude ξ) :
    D * e * ‖g‖ * ‖h‖ ≤ C * Real.exp (7 * ‖ξ‖) * Real.exp (L*p) * e := by
  have hw : 0 ≤ amplitude ξ := (Real.exp_pos _).le
  have hc := (by positivity : 0 ≤ D*B*B).trans hC
  have hexp : Real.exp (B*p) * Real.exp (B*p) ≤ Real.exp (L*p) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hL hp]
  calc
    _ ≤ D * e * (B * Real.exp (B*p) * amplitude ξ) *
        (B * Real.exp (B*p) * amplitude ξ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hh
        (norm_nonneg _) (by positivity)
    _ = D*B*B * (amplitude ξ * amplitude ξ) * (Real.exp (B*p) * Real.exp (B*p)) * e :=
      by ring
    _ ≤ _ := by
      rw [amplitude_sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) hexp
        (by positivity) (by positivity)) he

/-- The approximation part of lines 700–706. -/
theorem pair_error {u v a b : X} {A B C D Y t m σ : ℝ} (ξ : ℂ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (hy : 0 ≤ Y)
    (ht : 0 ≤ t) (hm : t ≤ m) (hσ : 0 < σ)
    (hC : D*B*(2*A+B)*realLoss σ ≤ C)
    (hu : ‖u‖ ≤ A * (1+t)^3 * amplitude ξ)
    (hv : ‖v‖ ≤ A * (1+t)^3 * amplitude ξ)
    (hea : ‖u-a‖ ≤ B * Real.exp (-(σ*m)) * amplitude ξ)
    (heb : ‖v-b‖ ≤ B * Real.exp (-(σ*m)) * amplitude ξ) :
    D * Y * ‖u-a‖ * ‖v‖ + D * Y * ‖a‖ * ‖v-b‖ ≤
      C * Real.exp (7 * ‖ξ‖) * Real.exp (-(σ/2*m)) * Y := by
  have hw : 0 ≤ amplitude ξ := (Real.exp_pos _).le
  have hsize := approximant_size ht (ht.trans hm) hσ hb hw hu hea
  have hfirst := mul_le_mul (mul_le_mul_of_nonneg_left hea (mul_nonneg hd hy))
    hv (norm_nonneg _) (by positivity)
  have hsecond := mul_le_mul (mul_le_mul_of_nonneg_left hsize (mul_nonneg hd hy))
    heb (norm_nonneg _) (by positivity)
  calc
    _ ≤ _ := add_le_add hfirst hsecond
    _ = D * B * (2*A+B) * (amplitude ξ * amplitude ξ) * Y *
      ((1+t)^3 * Real.exp (-(σ*m))) := by ring
    _ ≤ D * B * (2*A+B) * (amplitude ξ * amplitude ξ) * Y *
      (realLoss σ * Real.exp (-(σ/2*m))) :=
      mul_le_mul_of_nonneg_left (absorb_real_loss hσ ht hm) (by positivity)
    _ = D * B * (2*A+B) * realLoss σ * Real.exp (7 * ‖ξ‖) *
        Real.exp (-(σ/2*m)) * Y := by rw [amplitude_sq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) (Real.exp_pos _).le) hy

/-- Assemble the complex differentiability, zero value, circle estimate
and real-frequency estimate needed in Proposition 3.3. The pairing is
complex bilinear. There is no conjugate on the second field. -/
theorem profiles_from_branches
    {U V : ℂ → ℂ → X} {W R : ℝ → G → X} {e : ℝ → ℝ} {f : ℂ → ℂ}
    (P : X →L[ℂ] X →L[ℂ] ℂ) {α K Y A B D T σ : ℝ}
    (hα : 0 < α) (hk : 0 < K) (hy : 0 ≤ Y) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (ht : 0 ≤ T) (hσ : 0 < σ) (he : ∀ t, 0 ≤ e t)
    (left : Branch U W α K A B T σ) (right : Branch V R α K A B T σ)
    (h0 : ∀ ξ, P (U ξ 0) (V ξ 0) = (2 * Real.pi : ℂ) * f ξ)
    (dual : ∀ u v, ‖P u v‖ ≤ D * Y * ‖u‖ * ‖v‖)
    (measured : ∀ t ∈ Set.Icc (α*K) K, ∀ g h : G,
      ‖P (W t g) (R t h)‖ ≤ D * e t * ‖g‖ * ‖h‖) :
    Profiles (fun ξ z => P (U ξ z) (V ξ z)) f e α K Y
      (profileCost A B D σ) (profileRate T B) (σ/2) := by
  obtain ⟨_, hCc, hCm, hCe, _, hLc, hLm⟩ := profile_constants ha hb hd ht hσ
  refine ⟨?_, h0, ?_, ?_⟩
  · intro ξ
    exact (P.differentiable.comp (left.entire ξ)).clm_apply (right.entire ξ)
  · intro ξ N _ z hz
    exact (dual (U ξ z) (V ξ z)).trans
      (pair_circle ξ ha hd hy (Nat.cast_nonneg N) hCc hLc
        (left.on_circle ha ht ξ z hz) (right.on_circle ha ht ξ z hz))
  · intro ξ M h1 h16 t htk
    have ht0 := (mul_pos hα hk).le.trans htk.1
    have htm : t ≤ (M : ℝ) := by linarith only [hk, htk.2, h16]
    have hp : 0 ≤ price K M :=
      (Nat.cast_nonneg M).trans (le_mul_of_one_le_right (Nat.cast_nonneg M)
        (Helmholtz2D.Radius.denom_one hk (Nat.cast_nonneg M)))
    obtain ⟨g, hg, hega⟩ := left.approximate ξ M h1 h16 t htk
    obtain ⟨h, hh, hehb⟩ := right.approximate ξ M h1 h16 t htk
    have hm := (measured t htk g h).trans
      (pair_measured ξ hb hd hp (he t) hCm hLm hg hh)
    have herr := pair_error ξ ha hb hd hy ht0 htm hσ hCe
      (left.on_real ξ ht0) (right.on_real ξ ht0) hega hehb
    exact (replace_pair P dual (U ξ t) (V ξ t) (W t g) (R t h)).trans (add_le_add hm herr)

#print axioms pair_measured
#print axioms pair_error
#print axioms profiles_from_branches

/-- Supply the exact Fourier value at zero from a spatial representative
and the prescribed harmonic traces, without postulating the identity. -/
theorem profiles_from_fields
    {U V : ℂ → ℂ → X} {W R : ℝ → G → X} {e : ℝ → ℝ}
    (q : ℂ → ℂ) (evalX : X → ℂ → ℂ) (P : X →L[ℂ] X →L[ℂ] ℂ)
    {α K Y A B D T σ : ℝ}
    (hα : 0 < α) (hk : 0 < K) (hy : 0 ≤ Y) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (ht : 0 ≤ T) (hσ : 0 < σ) (he : ∀ t, 0 ≤ e t)
    (left : Branch U W α K A B T σ) (right : Branch V R α K A B T σ)
    (hu : ∀ ξ, SameDisk (evalX (U ξ 0)) (H₁ ξ))
    (hv : ∀ ξ, SameDisk (evalX (V ξ 0)) (H₂ ξ))
    (reprP : ∀ u v, P u v =
      ∫ x in ball (0 : ℂ) 1, q x * evalX u x * evalX v x)
    (dual : ∀ u v, ‖P u v‖ ≤ D * Y * ‖u‖ * ‖v‖)
    (measured : ∀ t ∈ Set.Icc (α*K) K, ∀ g h : G,
      ‖P (W t g) (R t h)‖ ≤ D * e t * ‖g‖ * ‖h‖) :
    Profiles (fun ξ z => P (U ξ z) (V ξ z)) (angularFourier q) e α K Y
      (profileCost A B D σ) (profileRate T B) (σ/2) := by
  refine profiles_from_branches P hα hk hy ha hb hd ht hσ he left right ?_ dual measured
  intro ξ
  rw [reprP]
  exact zero_frequency q (fun z => evalX (U ξ z)) (fun z => evalX (V ξ z)) ξ
    (hu ξ) (hv ξ)

/-- Proposition 3.3, now assembled directly from two solution branches,
the H²-product pairing and the measured-data inequality. -/
theorem fourier_ball_from_fields
    {U V : ℂ → ℂ → X} {W R : ℝ → G → X} {e : ℝ → ℝ}
    (q : ℂ → ℂ) (evalX : X → ℂ → ℂ) (P : X →L[ℂ] X →L[ℂ] ℂ)
    {α K₀ K Y A B D T σ : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hk₀ : 0 < K₀) (hk : K₀ ≤ K)
    (hy : 0 ≤ Y) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (ht : 0 ≤ T) (hσ : 0 < σ)
    (hq : IntegrableOn q (ball (0 : ℂ) 1))
    (hE : IntegrableOn e (Set.Icc (α*K) K)) (he : ∀ t, 0 ≤ e t)
    (left : Branch U W α K A B T σ) (right : Branch V R α K A B T σ)
    (hu : ∀ ξ, SameDisk (evalX (U ξ 0)) (H₁ ξ))
    (hv : ∀ ξ, SameDisk (evalX (V ξ 0)) (H₂ ξ))
    (reprP : ∀ u v, P u v =
      ∫ x in ball (0 : ℂ) 1, q x * evalX u x * evalX v x)
    (dual : ∀ u v, ‖P u v‖ ≤ D * Y * ‖u‖ * ‖v‖)
    (measured : ∀ t ∈ Set.Icc (α*K) K, ∀ g h : G,
      ‖P (W t g) (R t h)‖ ≤ D * e t * ‖g‖ * ‖h‖) :
    FourierBallBound (halfBall (angularFourier q)) K (bandMean e (α*K) K) Y
      (onset K₀ (profileRate T B))
      (ballCost (profileCost A B D σ) (dataRate (weightRate α) (σ/2) (profileRate T B)))
      (1/16) := by
  have hp := profiles_from_fields q evalX P hα (hk₀.trans_le hk) hy ha hb hd ht hσ
    he left right hu hv reprP dual measured
  obtain ⟨hc, _, _, _, hg, _, _⟩ := profile_constants ha hb hd ht hσ
  exact fourier_ball hα hα' hk₀ hk hy hc hg (by positivity : 0 < σ/2)
    (continuous_angularFourier hq) hE he hp

/-- Corollary 3.1, with the band [K/2,K] and data mean used in Theorem
1.1. All four output constants are chosen before the frequency, contrast,
measurement function, synthesis maps and interior solutions. -/
theorem small_from_fields {K₀ Y₀ A B D T σ : ℝ}
    (hk₀ : 0 < K₀) (hy₀ : 0 ≤ Y₀) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (ht : 0 ≤ T) (hσ : 0 < σ) :
    ∃ M d d' C : ℝ, 1 < M ∧ 0 < d ∧ 0 < d' ∧ 0 < C ∧
      ∀ (K δ Y : ℝ) (e : ℝ → ℝ) (q : ℂ → ℂ) (evalX : X → ℂ → ℂ)
      (P : X →L[ℂ] X →L[ℂ] ℂ) (U V : ℂ → ℂ → X) (W R : ℝ → G → X),
      K₀ ≤ K → 0 < δ → 0 ≤ Y → Y ≤ Y₀ →
      IntegrableOn q (ball (0 : ℂ) 1) →
      IntegrableOn e (Helmholtz.Data.band K) → (∀ t, 0 ≤ e t) →
      Helmholtz.Data.mean e K ≤ δ →
      Branch U W (1/2) K A B T σ → Branch V R (1/2) K A B T σ →
      (∀ ξ, SameDisk (evalX (U ξ 0)) (H₁ ξ)) →
      (∀ ξ, SameDisk (evalX (V ξ 0)) (H₂ ξ)) →
      (∀ u v, P u v = ∫ x in ball (0 : ℂ) 1, q x * evalX u x * evalX v x) →
      (∀ u v, ‖P u v‖ ≤ D * Y * ‖u‖ * ‖v‖) →
      (∀ t ∈ Helmholtz.Data.band K, ∀ g h : G,
        ‖P (W t g) (R t h)‖ ≤ D * e t * ‖g‖ * ‖h‖) →
      M * K ≤ Helmholtz2D.Radius.radius K δ →
      halfBall (angularFourier q) (2 * d * Helmholtz2D.Radius.radius K δ) ≤
        C * Real.exp (-(d' * Helmholtz2D.Radius.radius K δ)) := by
  obtain ⟨hc, _, _, _, hg, _, _⟩ := profile_constants ha hb hd ht hσ
  have hα : (0 : ℝ) < 1/2 := by norm_num
  obtain ⟨M, d, d', C, hM, hd₁, hd₂, hC, hs⟩ := small_from_profiles hα (by norm_num)
    hk₀ hy₀ hc hg (by positivity : 0 < σ/2)
  refine ⟨M, d, d', C, hM, hd₁, hd₂, hC, ?_⟩
  intro K δ Y e q evalX P U V W R hk hδ hy hyy hq hE he hmean left right hu hv reprP
    dual measured hbig
  have hk' := hk₀.trans_le hk
  have hband : Set.Icc ((1/2 : ℝ)*K) K = Helmholtz.Data.band K := by
    unfold Helmholtz.Data.band
    rw [show (1/2 : ℝ)*K = K/2 by ring]
  rw [← hband] at hE measured
  have hp := profiles_from_fields q evalX P hα hk' hy ha hb hd ht hσ
    he left right hu hv reprP dual measured
  exact hs K δ Y e _ _ hk hδ hy hyy (continuous_angularFourier hq) hE he
    ((mean_half e hk').trans_le hmean) hp hbig

#print axioms profiles_from_fields
#print axioms fourier_ball_from_fields
#print axioms small_from_fields
end Pairing
end Helmholtz.Continuation
end
