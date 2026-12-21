import DiskExpansion
import CircularGraf

/-!
# Identification of the Fourier columns by a scalar Bessel series

Class C, the interface between Lemmas 5.1 and 5.8. The convention for
J_n on real arguments is fixed by its convergent power series. The
signed coefficients are proved for both signs and at the origin.
The Hankel factors in a point-source expansion are a separate input.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Simple.CircularData
open Helmholtz.Concentration

def scalarCell (k : ℝ) (p : ℂ) (t : ℝ) (z : ℕ × ℕ) :=
  monomial k t z.1 z.2 p

def scalarGrouped (k : ℝ) (p : ℂ) (n : ℤ) :=
  ∑' z : Fiber n, scalarCell k p 0 z.val

theorem scalar_norm {k : ℝ} (hk : 0 ≤ k) {p : ℂ} (hp : ‖p‖ ≤ 1/4) (t : ℝ) :
    Summable (fun z => ‖scalarCell k p t z‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (major_pair hk)
  intro z
  obtain ⟨h₁,h₂⟩ := argument_size hk p t
  rw [scalarCell,monomial,norm_mul,term_norm,term_norm,h₁,h₂]
  have ht : k/2*‖p‖ ≤ k/8 :=
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ k/2)).trans_eq (by ring)
  unfold major
  gcongr

theorem scalar_sum {k : ℝ} (hk : 0 ≤ k) {p : ℂ} (hp : ‖p‖ ≤ 1/4) (t : ℝ) :
    HasSum (scalarCell k p t) (turn (k*ray p t)) := by
  have hs := (scalar_norm hk hp t).of_norm.hasSum
  have ht : Tendsto (fun L => ∑ z ∈ box L, scalarCell k p t z) atTop
      (𝓝 (∑' z, scalarCell k p t z)) := by
    have ht' : Tendsto (fun F : Finset (ℕ × ℕ) => ∑ z ∈ F, scalarCell k p t z) atTop
        (𝓝 (∑' z, scalarCell k p t z)) := hs
    exact ht'.comp box_exhaustive
  have hz := (exp_series (positiveArg k p t)).tendsto_sum_nat
  have hw := (exp_series (negativeArg k p t)).tendsto_sum_nat
  have he (L : ℕ) : (∑ z ∈ box L, scalarCell k p t z) =
      taylor (positiveArg k p t) L * taylor (negativeArg k p t) L := by
    rw [box,Finset.sum_product]
    simp only [scalarCell,monomial,taylor,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  have hm : Tendsto (fun L => ∑ z ∈ box L, scalarCell k p t z) atTop
      (𝓝 (turn (k*ray p t))) := by
    simp_rw [he]
    rw [wave_split]
    exact hz.mul hw
  rw [← tendsto_nhds_unique ht hm]
  exact hs

theorem scalar_grouped_norm {k : ℝ} (hk : 0 ≤ k) {p : ℂ} (hp : ‖p‖ ≤ 1/4) :
    Summable (fun n => ‖scalarGrouped k p n‖) := by
  let f (z : ℕ × ℕ) := ‖scalarCell k p 0 z‖
  let g (n : ℤ) := ∑' z : Fiber n, f z.val
  have hf (n : ℤ) : Summable (fun z : Fiber n => ‖scalarCell k p 0 z.val‖) :=
    (scalar_norm hk hp 0).comp_injective Subtype.val_injective
  have hs : HasSum (fun z : Σ n : ℤ, Fiber n => f z.2.val) (∑' z, f z) :=
    (Equiv.sigmaFiberEquiv winding).hasSum_iff.mpr (scalar_norm hk hp 0).hasSum
  have hg : HasSum g (∑' z, f z) := hs.sigma (fun n => (hf n).hasSum)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_tsum_le_tsum_norm (hf n)) hg.summable

theorem scalar_grouped_sum {k : ℝ} (hk : 0 ≤ k) {p : ℂ} (hp : ‖p‖ ≤ 1/4) (t : ℝ) :
    HasSum (fun n => sectionMode (scalarGrouped k p) n t) (turn (k*ray p t)) := by
  have hs : HasSum (fun z : Σ n : ℤ, Fiber n => scalarCell k p t z.2.val)
      (turn (k*ray p t)) :=
    (Equiv.sigmaFiberEquiv winding).hasSum_iff.mpr (scalar_sum hk hp t)
  refine hs.sigma ?_
  intro n
  have he : (fun z : Fiber n => scalarCell k p t z.val) =
      fun z : Fiber n => character (-n) t • scalarCell k p 0 z.val := by
    funext z
    have hm : winding (z.val.1,z.val.2) = n := z.property
    rw [scalarCell,monomial_angle,hm,same_character,smul_eq_mul] <;> rfl
  change HasSum (fun z : Fiber n => scalarCell k p t z.val)
    (sectionMode (scalarGrouped k p) n t)
  rw [he]
  have hf : Summable (fun z : Fiber n => ‖scalarCell k p 0 z.val‖) :=
    (scalar_norm hk hp 0).comp_injective Subtype.val_injective
  exact hf.of_norm.hasSum.const_smul (character (-n) t)

theorem scalar_projection {k : ℝ} (hk : 0 ≤ k) {p : ℂ} (hp : ‖p‖ ≤ 1/4) (n : ℤ) :
    incident k p n = periodC * scalarGrouped k p n := by
  have h := series_projection (scalarGrouped k p) (fun t => turn (k*ray p t))
    (scalar_grouped_norm hk hp) (scalar_grouped_sum hk hp) n
  rw [incident_arc]
  refine Eq.trans ?_ h
  unfold moment
  apply integral_congr_ae
  filter_upwards with t
  exact (column_value k p n t).symm

theorem grouped_representative {k : ℝ} (hk : 0 ≤ k) (n : ℤ) :
    ∀ᵐ x ∂μ, grouped hk n x = scalarGrouped k (point x) n := by
  have hm : column (positiveWave k) n = periodC • grouped hk n :=
    series_projection _ _ (grouped_norm hk) (grouped_sum hk) n
  have hv := incident_column point_measurable k
    (planeWave_integrable (μ := μ) point_measurable radius hk)
    (Filter.Eventually.of_forall (fun t => planeWave_value point_measurable k t)) n
  have hC : periodC ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold periodR; positivity)
  filter_upwards [hv,Lp.coeFn_smul periodC (grouped hk n)] with x hx hs
  change column (positiveWave k) n x = incident k (point x) n at hx
  rw [hm,hs,Pi.smul_apply,smul_eq_mul,scalar_projection hk (radius x) n] at hx
  exact mul_left_cancel₀ hC hx

def besselTerm (n j : ℕ) (t : ℝ) : ℂ :=
  (-1:ℂ)^j * ((t:ℂ)/2)^(2*j+n) / ((j.factorial:ℂ) * ((j+n).factorial:ℂ))

def bessel (n : ℕ) (t : ℝ) : ℂ := ∑' j, besselTerm n j t

def firstSize (n : ℕ) (t : ℝ) := (|t|/2)^n / (n.factorial:ℝ)
def ratioSize (n : ℕ) (t : ℝ) := (|t|/2)^2 / (n+1:ℝ)

theorem shifted_factorial (n j : ℕ) :
    (n.factorial:ℝ) * (n+1:ℝ)^j ≤ ((j+n).factorial:ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add,Nat.factorial_succ,Nat.cast_mul,pow_succ,← mul_assoc,
      mul_comm (↑(j+n+1) : ℝ)]
    apply mul_le_mul ih _ (by positivity) (by positivity)
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) j)]

theorem term_size (n j : ℕ) (t : ℝ) :
    ‖besselTerm n j t‖ ≤ firstSize n t * (ratioSize n t ^ j / (j.factorial:ℝ)) := by
  have h : 0 < (n.factorial:ℝ) * (n+1:ℝ)^j := by positivity
  have hj : 0 < (j.factorial:ℝ) := by positivity
  have hn (m : ℕ) : ‖(m:ℂ)‖ = (m:ℝ) := by
    rw [← Complex.ofReal_natCast,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  simp only [besselTerm,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,hn,Complex.norm_ofNat]
  calc
    _ ≤ (|t|/2)^(2*j+n) / ((j.factorial:ℝ) * ((n.factorial:ℝ) * (n+1:ℝ)^j)) := by
      apply div_le_div_of_nonneg_left (by positivity) (mul_pos hj h)
      exact mul_le_mul_of_nonneg_left (shifted_factorial n j) hj.le
    _ = _ := by
      unfold firstSize ratioSize
      rw [pow_add,pow_mul,div_pow]
      ring

theorem bessel_sum (n : ℕ) (t : ℝ) :
    Summable (fun j => ‖besselTerm n j t‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => term_size n j t)
    ((positive_series (ratioSize n t)).summable.mul_left (firstSize n t))

theorem bessel_bound (n : ℕ) (t : ℝ) :
    ‖bessel n t‖ ≤ firstSize n t * Real.exp (ratioSize n t) := by
  have hs := (positive_series (ratioSize n t)).mul_left (firstSize n t)
  exact (norm_tsum_le_tsum_norm (bessel_sum n t)).trans
    (((bessel_sum n t).tsum_le_tsum (fun j => term_size n j t) hs.summable).trans_eq hs.tsum_eq)

def posFiber (n : ℕ) : ℕ ≃ Fiber (n:ℤ) where
  toFun j := ⟨(j,j+n),by simp only [winding]; omega⟩
  invFun z := z.val.1
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨⟨i,j⟩,h⟩
    simp only [winding] at h
    apply Subtype.ext
    change (i,i+n) = (i,j)
    have e : i+n = j := by omega
    rw [e]

def negFiber (n : ℕ) : ℕ ≃ Fiber (-(n:ℤ)) where
  toFun j := ⟨(j+n,j),by simp only [winding]; omega⟩
  invFun z := z.val.2
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨⟨i,j⟩,h⟩
    simp only [winding] at h
    apply Subtype.ext
    change (j+n,j) = (i,j)
    have e : j+n = i := by omega
    rw [e]

theorem argument_product (k : ℝ) (p : ℂ) :
    positiveArg k p 0 * negativeArg k p 0 = -(((↑(k*‖p‖):ℂ)/2)^2) := by
  rw [positiveArg,negativeArg,turn_zero,mul_one,Complex.ofReal_mul]
  calc
    _ = (k:ℂ)^2 / 4 * Complex.I^2 * (p * conj p) := by ring
    _ = _ := by
      rw [Complex.I_sq,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
      ring

theorem argument_polar (k : ℝ) (p : ℂ) :
    negativeArg k p 0 = Complex.I * (conj p / (‖p‖:ℂ)) * ((↑(k*‖p‖):ℂ)/2) ∧
    positiveArg k p 0 = Complex.I * (p / (‖p‖:ℂ)) * ((↑(k*‖p‖):ℂ)/2) := by
  by_cases hp : p = 0
  · simp [hp,negativeArg,positiveArg]
  have he : (‖p‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
  rw [negativeArg,positiveArg,turn_zero,mul_one,Complex.ofReal_mul]
  constructor <;> field_simp <;> ring

theorem pair_terms {A B u : ℂ} {t : ℝ}
    (h : A * B = -(((t:ℂ)/2)^2)) (hb : B = Complex.I * u * ((t:ℂ)/2))
    (n j : ℕ) : term A j * term B (j+n) =
      Complex.I^n * u^n * besselTerm n j t := by
  unfold term
  rw [div_mul_div_comm,pow_add,← mul_assoc,← mul_pow,h,hb]
  unfold besselTerm
  rw [neg_eq_neg_one_mul (((t:ℂ)/2)^2),pow_add,pow_mul]
  simp only [mul_pow]
  ring

theorem scalar_positive (k : ℝ) (p : ℂ) (n : ℕ) :
    scalarGrouped k p (n:ℤ) = Complex.I^n * (conj p / (‖p‖:ℂ))^n * bessel n (k*‖p‖) := by
  rw [scalarGrouped,← (posFiber n).tsum_eq]
  change (∑' j : ℕ, term (positiveArg k p 0) j * term (negativeArg k p 0) (j+n)) = _
  simp_rw [pair_terms (argument_product k p) (argument_polar k p).1]
  rw [tsum_mul_left] <;> rfl

theorem scalar_negative (k : ℝ) (p : ℂ) (n : ℕ) :
    scalarGrouped k p (-(n:ℤ)) = Complex.I^n * (p / (‖p‖:ℂ))^n * bessel n (k*‖p‖) := by
  have h : negativeArg k p 0 * positiveArg k p 0 = -(((↑(k*‖p‖):ℂ)/2)^2) :=
    (mul_comm _ _).trans (argument_product k p)
  rw [scalarGrouped,← (negFiber n).tsum_eq]
  change (∑' j : ℕ, term (positiveArg k p 0) (j+n) * term (negativeArg k p 0) j) = _
  have he (j : ℕ) :
      term (positiveArg k p 0) (j+n) * term (negativeArg k p 0) j =
      Complex.I^n * (p / (‖p‖:ℂ))^n * besselTerm n j (k*‖p‖) :=
    (mul_comm _ _).trans (pair_terms h (argument_polar k p).2 n j)
  simp_rw [he]
  rw [tsum_mul_left] <;> rfl

theorem column_positive {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    ∀ᵐ x ∂μ, radialColumns hk (n:ℤ) x =
      (Angular.unitCoord x)^n * bessel n (k*‖x‖) := by
  unfold radialColumns
  filter_upwards [domain_ae,grouped_representative hk (n:ℤ),
    Lp.coeFn_smul ((Complex.I^(n:ℤ))⁻¹) (grouped hk (n:ℤ))] with x hx hg hs
  have hc : conj (conj (Angular.coord x)) = Angular.coord x := by simp
  rw [hs,Pi.smul_apply,smul_eq_mul,hg,scalar_positive,point,if_pos hx,hc,
    Complex.norm_conj,Angular.coord_norm,zpow_natCast,← mul_assoc,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero n Complex.I_ne_zero),one_mul]
  <;> rfl

theorem column_negative {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    ∀ᵐ x ∂μ, radialColumns hk (-(n:ℤ)) x =
      (-1:ℂ)^n * (conj (Angular.unitCoord x))^n * bessel n (k*‖x‖) := by
  unfold radialColumns
  filter_upwards [domain_ae,grouped_representative hk (-(n:ℤ)),
    Lp.coeFn_smul ((Complex.I^(-(n:ℤ)))⁻¹) (grouped hk (-(n:ℤ)))] with x hx hg hs
  rw [hs,Pi.smul_apply,smul_eq_mul,hg,scalar_negative,point,if_pos hx,
    Complex.norm_conj,Angular.coord_norm,zpow_neg,zpow_natCast,inv_inv,
    ← mul_assoc,← mul_assoc,← mul_pow,← sq,Complex.I_sq,Angular.unitCoord,
    map_div₀,Complex.conj_ofReal]

/-- The sign convention here specifies both the negative order and the
angular factor. At the center of the disk all nonzero modes vanish. -/
def cylindrical (k : ℝ) (n : ℤ) (x : Plane) : ℂ :=
  match n with
  | .ofNat j => (Angular.unitCoord x)^j * bessel j (k*‖x‖)
  | .negSucc j => (-1:ℂ)^(j+1) * (conj (Angular.unitCoord x))^(j+1) *
      bessel (j+1) (k*‖x‖)

theorem column_cylindrical {k : ℝ} (hk : 0 ≤ k) (n : ℤ) :
    ∀ᵐ x ∂μ, radialColumns hk n x = cylindrical k n x := by
  cases n with
  | ofNat j => exact column_positive hk j
  | negSucc j => exact column_negative hk (j+1)

theorem column_bound {k : ℝ} (hk : 0 ≤ k) (n : ℤ) :
    ∀ᵐ x ∂μ, ‖radialColumns hk n x‖ ≤
      firstSize n.natAbs (k*‖x‖) * Real.exp (ratioSize n.natAbs (k*‖x‖)) := by
  filter_upwards [column_cylindrical hk n] with x hx
  have hu : ‖Angular.unitCoord x‖ ≤ 1 := by
    by_cases h : x = 0
    · simp [h,Angular.unitCoord]
    rw [Angular.unitCoord,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      Angular.coord_norm,div_self (norm_ne_zero_iff.mpr h)]
  have hw (j : ℕ) : ‖Angular.unitCoord x‖^j * ‖bessel j (k*‖x‖)‖ ≤
      firstSize j (k*‖x‖) * Real.exp (ratioSize j (k*‖x‖)) :=
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans
      (bessel_bound _ _)
  rw [hx]
  cases n with
  | ofNat j =>
    simp only [cylindrical,norm_mul,norm_pow]
    exact hw j
  | negSucc j =>
    simp only [cylindrical,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_conj]
    exact hw (j+1)

#print axioms scalar_norm
#print axioms scalar_sum
#print axioms scalar_grouped_norm
#print axioms scalar_grouped_sum
#print axioms scalar_projection
#print axioms grouped_representative
#print axioms shifted_factorial
#print axioms term_size
#print axioms bessel_sum
#print axioms bessel_bound
#print axioms argument_product
#print axioms argument_polar
#print axioms pair_terms
#print axioms scalar_positive
#print axioms scalar_negative
#print axioms column_positive
#print axioms column_negative
#print axioms column_cylindrical
#print axioms column_bound

end Helmholtz.Optimality.AngularParity.Disk
end
