import InxSource

/-!
Paper 1449–1472. Convert the exact integer tail into an estimate
uniform in both media, spatial measure and all real k ≥ k₀ > 0.
The response estimate is used on the difference and keeps its full
linear contrast. These arguments do not assume exponential decay of
either physical field.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

theorem wide_sqrt_add_le (x y : ℝ) :
    Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hu (z : ℝ) : z ≤ Real.sqrt z ^ 2 := by
    rcases le_total z 0 with hz | hz
    · exact hz.trans (sq_nonneg _)
    · exact (Real.sq_sqrt hz).symm.le
  nlinarith only [hu x, hu y,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

theorem exponential_power {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (m : ℕ) :
    Real.exp (-(t*x)) * x^m ≤ (m.factorial:ℝ)/t^m := by
  have hd : 0 < (m.factorial:ℝ) := by positivity
  have hs := positive_series (t*x)
  have hterm : (t*x)^m / (m.factorial:ℝ) ≤ Real.exp (t*x) :=
    (hs.summable.le_tsum m (fun i _ => by positivity)).trans_eq hs.tsum_eq
  rw [Real.exp_neg,inv_mul_eq_div,div_le_div_iff₀ (Real.exp_pos _) (pow_pos ht _)]
  exact (le_of_eq (by rw [← mul_pow,mul_comm] : x^m*t^m = (t*x)^m)).trans
    (((div_le_iff₀ hd).mp hterm).trans_eq (by ring))

theorem tail_decay {q R : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hR : 0 < R)
    (p : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 0 < k →
      geometric q ^ index q (k*R) * (1+k)^p ≤ C * (k^(-D))^2 := by
  let t := saving q * splitRatio q * R
  let m := p + ⌈2*D⌉₊
  have hs := saving_pos hq h₁
  have ha := split_pos hq
  have ht : 0 < t := mul_pos (mul_pos hs ha) hR
  refine ⟨Real.exp (saving q+t) * ((m.factorial:ℝ)/t^m),by positivity,?_⟩
  intro k hk
  have he : geometric q ^ index q (k*R) ≤
      Real.exp (saving q+t) * Real.exp (-(t*(1+k))) := by
    rw [geometric,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    have hn := Nat.lt_floor_add_one (splitRatio q*(k*R))
    unfold index t
    nlinarith only [mul_le_mul_of_nonneg_left hn.le hs.le]
  have hb : (k^D)^2 ≤ (1+k)^⌈2*D⌉₊ := by
    rw [← Real.rpow_mul_natCast hk.le,← Real.rpow_natCast (1+k)]
    push_cast
    refine (Real.rpow_le_rpow hk.le (show k ≤ 1+k by linarith) (by positivity)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+k)
      ((le_of_eq (mul_comm D 2)).trans (Nat.le_ceil _))
  rw [Real.rpow_neg hk.le,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hl := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (1+k)^p)
  refine (mul_le_mul hl hb (by positivity) (by positivity)).trans ?_
  calc
    _ = Real.exp (saving q+t) * (Real.exp (-(t*(1+k))) * (1+k)^m) := by
      rw [show m = p + ⌈2*D⌉₊ from rfl,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exponential_power ht (by positivity) m) (by positivity)

def sizeCost (q R : ℝ) :=
  ((2*splitRatio q*R+1) + (1-Real.sqrt (geometric q))⁻¹)

theorem sqrt_ratio {q : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) :
    Real.sqrt (geometric q) < 1 := by
  nlinarith [Real.sqrt_nonneg (geometric q),Real.sq_sqrt (geometric_pos q).le,geometric_lt hq h₁]

theorem size_pos {q R : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hR : 0 < R) :
    0 < sizeCost q R := by
  have hp := sub_pos.mpr (sqrt_ratio hq h₁)
  have hs := split_pos hq
  unfold sizeCost
  positivity

theorem column_decreases {q R k k₀ : ℝ} (h₁ : q < 1) (hR : 0 < R) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k) : columnSize q (k*R) ≤ columnSize q (k₀*R) := by
  have hp := sub_pos.mpr (split_lt h₁)
  have hq := mul_pos hp (mul_pos hk₀ hR)
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hR.le) hp.le
  unfold columnSize
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr hq) (Real.sqrt_le_sqrt hb)) (by norm_num)

theorem major_linear {q R k k₀ : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hR : 0 < R)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k) :
    majorSum (columnSize q (k*R)) (geometric q) (index q (k*R)) ≤
      columnSize q (k₀*R) * (sizeCost q R * (1+k)) := by
  have hp := sub_pos.mpr (sqrt_ratio hq h₁)
  have hs := (split_pos hq)
  have hk' := hk₀.trans_le hk
  unfold majorSum
  refine mul_le_mul (column_decreases h₁ hR hk₀ hk) ?_ (by positivity) (column_nonneg _ _)
  have hn : (index q (k*R):ℝ) ≤ splitRatio q * (k*R) := Nat.floor_le (by positivity)
  unfold sizeCost
  nlinarith only [hn,hk'.le,mul_nonneg (inv_nonneg.mpr hp.le) hk'.le,
    mul_nonneg hs.le hR.le]

def polyCost (q R k₀ X V : ℝ) :=
  R^2 * (2 * (‖periodC‖ * X)^2 * V^2 * columnSize q (k₀*R) *
    (columnSize q (k₀*R)*sizeCost q R)^3)

theorem poly_nonneg {q R : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hR : 0 < R)
    (k₀ X V : ℝ) : 0 ≤ polyCost q R k₀ X V := by
  have hs := size_pos hq h₁ hR
  have hc := column_nonneg q (k₀*R)
  unfold polyCost
  positivity

def genericError {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V q k R : ℝ) (B : Response E) :=
  2*k * responseBound B * V^2 * columnSize q (k*R) *
    geometric q ^ index q (k*R) *
    majorSum (columnSize q (k*R)) (geometric q) (index q (k*R)) ^ 3

theorem generic_bound {q k₀ R X V : ℝ} (hq : 0 ≤ q) (h₁ : q < 1)
    (hR : 0 < R) (hk₀ : 0 < k₀) (p : ℕ) {k : ℝ} (hk : k₀ ≤ k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : ℝ} (hv : 0 ≤ U) (hV : U ≤ V) {B : Response E} {Δ : ℝ} (hb : ‖B‖ ≤ X*(1+k)^p*Δ) :
    R^2 * genericError U q k R B ≤ polyCost q R k₀ X V *
      (geometric q^index q (k*R) * (1+k)^(2*p+4)) * Δ^2 := by
  have hk' := hk₀.trans_le hk
  have hc := column_nonneg q (k*R)
  have hc' := column_nonneg q (k₀*R)
  have hs := size_pos hq h₁ hR
  have hm := (tsum_nonneg (source_nonneg q (k*R))).trans (source_summable hq h₁ (k*R)).2
  have hr : 0 ≤ responseBound B := sq_nonneg _
  have hρ := geometric_pos q
  have hB : responseBound B ≤ (‖periodC‖*(X*(1+k)^p*Δ))^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) _
  unfold genericError
  calc
    _ ≤ R^2 * (2*(1+k) * (‖periodC‖*(X*(1+k)^p*Δ))^2 * V^2 *
        columnSize q (k₀*R) * geometric q^index q (k*R) *
        (columnSize q (k₀*R)*(sizeCost q R*(1+k)))^3) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul _ (pow_le_pow_left₀ hm (major_linear hq h₁ hR hk₀ hk) 3)
        (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul _ (column_decreases h₁ hR hk₀ hk) hc (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ hv hV 2) (by positivity) (by positivity)
      exact mul_le_mul (by linarith) hB hr (by positivity)
    _ = _ := by
      rw [polyCost,pow_add,show 2*p=p*2 by omega,pow_mul]
      ring

theorem polynomial_bound {q k₀ R X V : ℝ} (hq : 0 ≤ q) (h₁ : q < 1)
    (hR : 0 < R) (hk₀ : 0 < k₀) (p : ℕ) {k : ℝ} (hk : k₀ ≤ k)
    {ν : Measure Plane} [IsFiniteMeasure ν] (hV : ν.real univ ≤ V)
    {B : Response (Field ν)} {Δ : ℝ} (hb : ‖B‖ ≤ X*(1+k)^p*Δ) :
    R^2 * errorTerm q k R B ≤ polyCost q R k₀ X V *
      (geometric q^index q (k*R) * (1+k)^(2*p+4)) * Δ^2 :=
  generic_bound hq h₁ hR hk₀ p hk ENNReal.toReal_nonneg hV hb

/-- The response cost and the volume budget are fixed before every
frequency and contrast. In particular Δ = 0 is allowed. -/
theorem transfer_all {H : Profile} (d : Relations H) (h : Nicholson H)
    {q R k₀ : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hR : 0 < R) (hk₀ : 0 < k₀)
    (p : ℕ) (X V : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ E : ℝ, 0 < E ∧
      ∀ (k : ℝ) (h₀ : k₀ ≤ k), InteriorGraf H k R →
      ∀ (ν : Measure Plane) [IsFiniteMeasure ν] (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R),
        ν.real univ ≤ V → ∀ (B : Response (Field ν)) (Δ : ℝ), 0 ≤ Δ →
        ‖B‖ ≤ X*(1+k)^p*Δ → ∀ F P : Bool → ℝ → ℝ → ℂ,
        SameProbe d h h₁ (hk₀.trans_le h₀) hR hz B F P →
        c * arcError F ≤ Real.sqrt (k * boundaryErrorSq R P) ∧
        Real.sqrt (k * boundaryErrorSq R P) ≤ C * arcError F + E * k^(-D) * Δ := by
  obtain ⟨A,ha,hA⟩ := two_sided d h hq h₁ hR hk₀
  have hp := sub_pos.mpr (split_lt h₁)
  have hl : 0 < R^2 * lowBound (lowConstant q R) := by unfold lowBound lowConstant; positivity
  refine ⟨(Real.sqrt A)⁻¹,Real.sqrt (R^2 * lowBound (lowConstant q R)),
    by positivity,by positivity,?_⟩
  intro D hD
  obtain ⟨M,hM,hm⟩ := tail_decay hq h₁ hR (2*p+4) hD.le
  have hb₀ := poly_nonneg hq h₁ hR k₀ X V
  refine ⟨Real.sqrt (polyCost q R k₀ X V * M + 1),by positivity,?_⟩
  intro k h₀ hg ν _ hz hv B Δ hΔ hb F P hF
  have hk := hk₀.trans_le h₀
  obtain ⟨hL,hU⟩ := hA k h₀ hg ν hz B F P hF
  have hn : 0 ≤ arcError F := Real.sqrt_nonneg _
  constructor
  · have hw := Real.sqrt_le_sqrt hL
    rw [Real.sqrt_sq hn,Real.sqrt_mul ha.le] at hw
    rw [inv_mul_eq_div,div_le_iff₀ (Real.sqrt_pos.mpr ha),mul_comm]
    exact hw
  · have he : R^2 * errorTerm q k R B ≤
        (polyCost q R k₀ X V * M + 1) * (k^(-D))^2 * Δ^2 := by
      refine (polynomial_bound hq h₁ hR hk₀ p h₀ hv hb).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left (hm k hk) hb₀).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hw := Real.sqrt_le_sqrt (hU.trans (add_le_add le_rfl he))
    refine hw.trans (wide_sqrt_add_le _ _ |>.trans ?_)
    rw [Real.sqrt_mul hl.le,Real.sqrt_sq hn,
      Real.sqrt_mul (by positivity : 0 ≤ (polyCost q R k₀ X V * M + 1) * (k^(-D))^2),
      Real.sqrt_mul (by positivity : 0 ≤ polyCost q R k₀ X V * M + 1),Real.sqrt_sq hΔ,Real.sqrt_sq (Real.rpow_nonneg hk.le _)]

#print axioms exponential_power
#print axioms tail_decay
#print axioms sqrt_ratio
#print axioms size_pos
#print axioms column_decreases
#print axioms major_linear
#print axioms poly_nonneg
#print axioms generic_bound
#print axioms polynomial_bound
#print axioms transfer_all

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
