import InxStar

/-!
Lemma 5.1, TeX 1449. Recover the one-variable angular energy by testing
the already established two-variable comparison with a rank-one response.
This avoids assuming either a Fourier multiplier norm or an operator
bound on W. The test vector is arbitrary in the spatial Hilbert space.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

variable {ν : Measure Plane} [IsFiniteMeasure ν]

def row (S : EndField ν) (x : Field ν) : Field ν →L[ℂ] ℂ :=
  (innerSL ℂ (barField x)).comp (1+S)

theorem row_apply (S : EndField ν) (x y : Field ν) :
    row S x y = couple (y + S y) x := couple_symm x _

theorem row_bound (S : EndField ν) (x : Field ν) :
    ‖row S x‖ ≤ ‖1+S‖ * ‖x‖ := by
  refine (row S x).opNorm_le_bound (by positivity) ?_
  intro y
  change ‖inner ℂ (barField x) ((1+S : EndField ν) y)‖ ≤ _
  refine (norm_inner_le_norm _ _).trans ?_
  rw [bar_norm]
  exact (mul_le_mul_of_nonneg_left ((1+S : EndField ν).le_opNorm y)
    (norm_nonneg _)).trans_eq (by ring)

def rankResponse (S : EndField ν) (x : Field ν) : Response (Field ν) :=
  (row S x).smulRight (row S x)

theorem rank_apply (S : EndField ν) (x g f : Field ν) :
    rankResponse S x g f = row S x g * row S x f := rfl

theorem rank_norm (S : EndField ν) (x : Field ν) :
    ‖rankResponse S x‖ ≤ ‖1+S‖^2 * ‖x‖^2 := by
  refine (rankResponse S x).opNorm_le_bound (by positivity) ?_
  intro g
  change ‖row S x g • row S x‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ (‖row S x‖ * ‖g‖) * ‖row S x‖ :=
      mul_le_mul_of_nonneg_right ((row S x).le_opNorm g) (norm_nonneg _)
    _ = ‖row S x‖^2 * ‖g‖ := by ring
    _ ≤ _ := by
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (row_bound S x) 2) (norm_nonneg _)

def rowPower (S : EndField ν) (x : Field ν) (u : ℝ → Field ν) :=
  ∫ t, ‖row S x (u t)‖^2 ∂angles

theorem rank_energy (S : EndField ν) (x : Field ν) {g f : ℝ → Field ν}
    (hg : Continuous g) (hf : Continuous f) (c : ℂ) :
    areaEnergy (measurement (rankResponse S x) g f c) =
      ‖c‖^2 * rowPower S x g * rowPower S x f := by
  have hc := measurement_cont (rankResponse S x) hg hf c
  have hi : Integrable (fun z : ℝ × ℝ => ‖measurement (rankResponse S x) g f c z.1 z.2‖^2)
      (angles.prod angles) := angular_mem (hc.norm.pow 2)
  calc
    _ = ∫ β, ∫ α, ‖c‖^2 * ‖row S x (g β)‖^2 * ‖row S x (f α)‖^2
        ∂angles ∂angles := by
      rw [areaEnergy,angularArea,integral_prod _ hi]
      refine integral_congr_ae ?_
      filter_upwards with β
      refine integral_congr_ae ?_
      filter_upwards with α
      change ‖measurement (rankResponse S x) g f c β α‖^2 = _
      simp only [measurement,rank_apply,norm_mul,mul_pow,mul_assoc]
    _ = _ := by
      simp_rw [integral_const_mul]
      rw [integral_mul_const,integral_const_mul]
      rfl

theorem incoming_bar (k t : ℝ) :
    incoming ν k t = barField (outgoing ν k t) := by
  apply Lp.ext
  filter_upwards [incoming_value (ν := ν) k t,outgoing_value (ν := ν) k t,
    bar_point (outgoing ν k t)] with z hi ho hb
  rw [hi,hb,ho,neg_mul]
  simp [turn_formula, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem row_flux {k : ℝ} {G A S : EndField ν} {a : Field ν}
    (hg : Reciprocal G) (hj : FreeFlux k G) (ha : Multiplies a A)
    (hr : barField a = a) (hs : VolumeEquation k G A S) (x : Field ν) :
    rowPower S x (outgoing ν k) = 8*π*(inner ℂ x (full G S x)).im ∧
    rowPower S x (incoming ν k) = 8*π*(inner ℂ x (full G S x)).im := by
  unfold rowPower
  simp_rw [row_apply]
  refine ⟨volume_flux hg hj ha hr hs x,?_⟩
  simp_rw [incoming_bar,transpose_push hg (symmetric_multiplier ha) hs]
  rw [free_bar_flux hg hj,flux_identity ha hr hs]

theorem far_norm_sq {k : ℝ} (hk : 0 < k) :
    ‖farPrefactor k‖^2 = (8*π*k)⁻¹ := by
  change ‖turn (π/4) / (Real.sqrt (8*π*k):ℂ)‖^2 = _
  rw [norm_div,turn_unit,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow,one_pow,Real.sq_sqrt (by positivity),one_div]

theorem rank_far_budget {k C : ℝ} (hk : 0 < k)
    {G A S : EndField ν} {a : Field ν}
    (hg : Reciprocal G) (hj : FreeFlux k G) (ha : Multiplies a A)
    (hr : barField a = a) (hs : VolumeEquation k G A S)
    (hC : ‖full G S‖ ≤ C/k)
    {r : ℝ} (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ r) (x : Field ν) :
    k^3 * areaEnergy (measurement (rankResponse S x)
      (outgoing ν k) (incoming ν k) (farPrefactor k)) ≤
      8 * π * C^2 * ‖x‖^4 := by
  obtain ⟨ho,hi⟩ := expansion_both ν hk.le hz
  obtain ⟨h₁,h₂⟩ := row_flux hg hj ha hr hs x
  have hb : |(inner ℂ x (full G S x)).im| ≤ C/k * ‖x‖^2 := by
    refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_left ((full G S).le_opNorm x) (norm_nonneg _)).trans ?_
    exact (le_of_eq (by ring : ‖x‖ * (‖full G S‖ * ‖x‖) = ‖full G S‖ * ‖x‖^2)).trans
      (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  rw [rank_energy S x ho.1 hi.1,far_norm_sq hk,h₁,h₂]
  calc
    _ = (8*π*k^2) * |(inner ℂ x (full G S x)).im|^2 := by
      rw [sq_abs]
      have hp := Real.pi_pos
      field_simp <;> ring
    _ ≤ (8*π*k^2) * (C/k * ‖x‖^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) (by positivity)
    _ = _ := by field_simp <;> ring

theorem rank_tail {q R k₀ X : ℝ} (hq : 0 ≤ q) (h₁ : q < 1)
    (hR : 0 < R) (hk₀ : 0 < k₀) (ν : Measure Plane) [IsFiniteMeasure ν] :
    ∃ Z : ℝ, 0 < Z ∧ ∀ k : ℝ, k₀ ≤ k →
      ∀ S : EndField ν, ‖1+S‖ ≤ X*(1+k) → ∀ x : Field ν,
        k^3 * (R^2 * errorTerm q k R (rankResponse S x)) ≤ Z * ‖x‖^4 := by
  let V := ν.real univ
  let B := polyCost q R k₀ (X^2) V
  have hb : 0 ≤ B := poly_nonneg hq h₁ hR _ _ _
  obtain ⟨M,hM,hm⟩ := tail_decay hq h₁ hR 8 (show 0 ≤ (3:ℝ)/2 by norm_num)
  refine ⟨B*M+1,by positivity,?_⟩
  intro k h₀ S hS x
  have hk := hk₀.trans_le h₀
  have ht : ‖rankResponse S x‖ ≤ X^2 * (1+k)^2 * ‖x‖^2 := by
    rw [← mul_pow]
    exact (rank_norm S x).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hS _) (sq_nonneg _))
  have hcost := polynomial_bound hq h₁ hR hk₀ 2 h₀ (V := V) le_rfl ht
  have he := (hcost.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm k hk) hb) (sq_nonneg _)))
  rw [Real.rpow_neg hk.le,inv_pow,half_three hk] at he
  calc
    _ ≤ k^3 * (B * (M * (k^3)⁻¹) * (‖x‖^2)^2) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = B*M * ‖x‖^4 := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem rank_point {H : Profile} (d : Relations H) (h : Nicholson H)
    {q R k₀ C X : ℝ} (hq : 0 ≤ q) (h₁ : q < 1)
    (hR : 0 < R) (hk₀ : 0 < k₀) (ν : Measure Plane) [IsFiniteMeasure ν]
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) :
    ∃ L : ℝ, 0 < L ∧ ∀ k : ℝ, ∀ h₀ : k₀ ≤ k, InteriorGraf H k R →
      ∀ (a : Field ν) (G A S : EndField ν), Reciprocal G → FreeFlux k G →
        Multiplies a A → barField a = a → VolumeEquation k G A S →
        ‖full G S‖ ≤ C/k → ‖1+S‖ ≤ X*(1+k) → ∀ x : Field ν,
      k^2 * R * rowPower S x (source d h h₁ (hk₀.trans_le h₀) hR hz) ≤ L * ‖x‖^2 := by
  obtain ⟨Z,hZ,hz'⟩ := rank_tail (X := X) hq h₁ hR hk₀ ν
  let U := lowBound (lowConstant q R)
  have hu : 0 ≤ U := by unfold U lowBound; positivity
  let L := R^2 * U * (8*π*C^2) + Z
  have hl : 0 < L := by unfold L; positivity
  refine ⟨Real.sqrt L,by positivity,?_⟩
  intro k h₀ hg a G A S hG hj ha hr hs hC hS x
  have hk := hk₀.trans_le h₀
  let p := source d h h₁ hk hR hz
  have hp : Continuous p := (expanded_source d h hq h₁ hk hR hz hg).1
  have he := data_upper d h hq h₁ hk hR hz hg (rankResponse S x)
  rw [rank_energy S x hp hp,norm_one,one_pow,one_mul] at he
  let F := measurement (rankResponse S x) (outgoing ν k) (incoming ν k) (farPrefactor k)
  have hb : (k^2 * R * rowPower S x p)^2 ≤ L * (‖x‖^2)^2 := by
    calc
      _ = k^3 * R^2 * (k * (rowPower S x p * rowPower S x p)) := by ring
      _ ≤ k^3 * R^2 * (U * areaEnergy F + errorTerm q k R (rankResponse S x)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = R^2 * U * (k^3 * areaEnergy F) +
          k^3 * (R^2 * errorTerm q k R (rankResponse S x)) := by ring
      _ ≤ R^2 * U * (8*π*C^2*‖x‖^4) + Z * ‖x‖^4 :=
        add_le_add (mul_le_mul_of_nonneg_left
          (rank_far_budget hk hG hj ha hr hs hC hz x) (by positivity)) (hz' k h₀ S hS x)
      _ = _ := by unfold L; ring
  have hrow : 0 ≤ rowPower S x p := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hh := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq (by positivity),Real.sqrt_mul hl.le,Real.sqrt_sq (sq_nonneg _)] at hh
  exact hh

#print axioms row_apply
#print axioms row_bound
#print axioms rank_apply
#print axioms rank_norm
#print axioms rank_energy
#print axioms incoming_bar
#print axioms row_flux
#print axioms far_norm_sq
#print axioms rank_far_budget
#print axioms rank_tail
#print axioms rank_point

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
