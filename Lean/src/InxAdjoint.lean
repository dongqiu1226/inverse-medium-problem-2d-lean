import InxOperators

/-!
Lemma 5.1, TeX 1453, 1459. Put J T₁ J on the outgoing leg,
where J denotes pointwise complex conjugation. This operation is
bounded and complex linear, and the remaining volume operator is
unchanged. The equality below is for the actual angular energy.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

variable {ν : Measure Plane} [IsFiniteMeasure ν]

def reflectCore (S : EndField ν) : Field ν →ₗ[ℂ] Field ν where
  toFun x := barField (S (barField x))
  map_add' := by
    intro x y
    rw [bar_add,map_add,bar_add]
  map_smul' := by
    intro c x
    rw [bar_scale,map_smul,bar_scale]
    simp

def reflected (S : EndField ν) : EndField ν :=
  (reflectCore S).mkContinuous ‖S‖ (fun x => by
    change ‖barField (S (barField x))‖ ≤ _
    rw [bar_norm]
    exact (S.le_opNorm _).trans_eq (by rw [bar_norm]))

theorem reflected_apply (S : EndField ν) (x : Field ν) :
    reflected S x = barField (S (barField x)) := rfl

theorem reflected_total (S : EndField ν) (x : Field ν) :
    x + reflected S x = barField (barField x + S (barField x)) := by
  rw [reflected_apply,bar_add,bar_involution]

theorem reflected_norm (S : EndField ν) :
    ‖1 + reflected S‖ ≤ ‖1+S‖ := by
  refine (1+reflected S : EndField ν).opNorm_le_bound (norm_nonneg _) ?_
  intro x
  change ‖x + reflected S x‖ ≤ _
  rw [reflected_total,bar_norm]
  exact ((1+S : EndField ν).le_opNorm (barField x)).trans_eq (by rw [bar_norm])

theorem at_lifts (k : ℝ) {v : Field ν} {M : EndField ν} (hv : Multiplies v M)
    (S T : EndField ν) (g f : Field ν) :
    pairResponse k v M S T (lift v M g) (lift v M f) =
      (k:ℂ)^2 * couple (g+S g) (M (f+T f)) := by
  change (k:ℂ)^2 * couple (left S (lift v M g)) (right v M T (lift v M f)) = _
  rw [left_on_lift,right_on_lift hv]

theorem reflected_row {k : ℝ} {G A S : EndField ν} {a : Field ν}
    (hg : Reciprocal G) (hj : FreeFlux k G)
    (ha : Multiplies a A) (hr : barField a = a) (hs : VolumeEquation k G A S)
    (x : Field ν) (c : ℂ) :
    (∫ t, ‖c * ((k:ℂ)^2 * couple (outgoing ν k t + reflected S (outgoing ν k t)) x)‖^2
      ∂angles) =
    (∫ t, ‖c * ((k:ℂ)^2 * couple (outgoing ν k t + S (outgoing ν k t)) x)‖^2
      ∂angles) := by
  simp_rw [← mul_assoc c,norm_mul (c*(k:ℂ)^2),mul_pow,integral_const_mul]
  congr 1
  simp_rw [reflected_total]
  exact (adjoint_flux hg hj ha hr hs x).trans (volume_flux hg hj ha hr hs x).symm

theorem probe_norm (k t : ℝ) :
    ‖outgoing ν k t‖ ≤ Real.sqrt (area ν) ∧
    ‖incoming ν k t‖ ≤ Real.sqrt (area ν) := by
  have h₁ : ∀ᵐ z ∂ν, ‖outgoing ν k t z‖^2 ≤ 1 := by
    filter_upwards [outgoing_value (ν := ν) k t] with z he
    rw [he,turn_unit,one_pow]
  have h₂ : ∀ᵐ z ∂ν, ‖incoming ν k t z‖^2 ≤ 1 := by
    filter_upwards [incoming_value (ν := ν) k t] with z he
    rw [he,turn_unit,one_pow]
  have hu := Real.sqrt_le_sqrt (norm_sq_bound h₁)
  have hv := Real.sqrt_le_sqrt (norm_sq_bound h₂)
  rw [Real.sqrt_sq (norm_nonneg _),mul_one] at hu hv
  exact ⟨hu,hv⟩

theorem measured_integrable {k r : ℝ} (hk : 0 < k) (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ r)
    (L : Field ν →L[ℂ] Pair ν) (B : Response (Pair ν)) (c : ℂ) :
    Integrable (fun z : ℝ × ℝ =>
      ‖measurement B (L ∘ outgoing ν k) (L ∘ incoming ν k) c z.1 z.2‖^2) angularArea := by
  obtain ⟨ho,hi⟩ := expansion_both ν hk.le hz
  have hg := L.continuous.comp ho.1
  have hf := L.continuous.comp hi.1
  exact angular_mem ((measurement_cont B hg hf c).norm.pow 2)

theorem area_rows {F : ℝ → ℝ → ℂ}
    (hi : Integrable (fun z : ℝ × ℝ => ‖F z.1 z.2‖^2) angularArea) :
    areaEnergy F = ∫ α, ∫ β, ‖F β α‖^2 ∂angles ∂angles := by
  rw [areaEnergy,integral_prod _ hi]
  exact integral_integral_swap (f := fun β α => ‖F β α‖^2) hi

theorem reflected_far {k r : ℝ} (hk : 0 < k) (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ r)
    {G A S T M : EndField ν} {a v : Field ν}
    (hg : Reciprocal G) (hj : FreeFlux k G)
    (ha : Multiplies a A) (hr : barField a = a) (hs : VolumeEquation k G A S)
    (hv : Multiplies v M) (c : ℂ) :
    let g := lift v M ∘ outgoing ν k
    let f := lift v M ∘ incoming ν k
    areaEnergy (measurement (pairResponse k v M (reflected S) T) g f c) =
      areaEnergy (measurement (pairResponse k v M S T) g f c) := by
  dsimp only
  rw [area_rows (measured_integrable hk hz _ _ _),area_rows (measured_integrable hk hz _ _ _)]
  refine integral_congr_ae ?_
  filter_upwards with α
  simp_rw [measurement,Function.comp_apply,at_lifts k hv]
  exact reflected_row hg hj ha hr hs (M (incoming ν k α + T (incoming ν k α))) c

def starKernel (k : ℝ) (M S T : EndField ν) (p : ℝ → Field ν) (β α : ℝ) :=
  inner ℂ ((Real.sqrt k : ℂ) • (p β+S (p β)))
    (M ((Real.sqrt k : ℂ) • (p α+T (p α))))

theorem star_value {k : ℝ} (hk : 0 < k) {v : Field ν} {M : EndField ν}
    (hv : Multiplies v M) (S T : EndField ν) (p : ℝ → Field ν) (β α : ℝ) :
    measurement (pairResponse k v M (reflected S) T)
        (lift v M ∘ (barField ∘ p)) (lift v M ∘ p) 1 β α =
      (k:ℂ) * starKernel k M S T p β α := by
  have hr : (Real.sqrt k : ℂ)^2 = (k:ℂ) := by exact_mod_cast Real.sq_sqrt hk.le
  simp only [measurement,Function.comp_apply,one_mul,at_lifts k hv,reflected_total,
    bar_involution,couple,starKernel,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  linear_combination -(k:ℂ) * inner ℂ (p β+S (p β)) (M (p α+T (p α))) * hr

def starEnergy (k R : ℝ) (M S T : EndField ν) (p : ℝ → Field ν) :=
  ∫ z, ‖starKernel k M S T p z.1 z.2‖^2 ∂((radiusArc R).prod (radiusArc R))

theorem star_energy {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (hg : InteriorGraf H k R)
    {v : Field ν} {M : EndField ν} (hv : Multiplies v M) (S T : EndField ν) :
    let p := source d h h₁ hk hR hz
    let B := pairResponse k v M (reflected S) T
    let L := lift v M
    k^2 * starEnergy k R M S T p =
      R^2 * areaEnergy (measurement B (L ∘ p) (L ∘ p) 1) := by
  dsimp only
  rw [← first_source_invariant d h hq h₁ hk hR hz hg,starEnergy,boundary_pair hR.le,
    integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,areaEnergy]
  simp_rw [star_value hk hv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le,
    mul_pow,integral_const_mul]
  change k^2 * (R^2 * (∫ z, ‖starKernel k M S T (source d h h₁ hk hR hz) z.1 z.2‖^2
      ∂angularArea)) = _
  ring

#print axioms reflected_apply
#print axioms reflected_total
#print axioms reflected_norm
#print axioms at_lifts
#print axioms reflected_row
#print axioms probe_norm
#print axioms measured_integrable
#print axioms area_rows
#print axioms reflected_far
#print axioms star_value
#print axioms star_energy

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
