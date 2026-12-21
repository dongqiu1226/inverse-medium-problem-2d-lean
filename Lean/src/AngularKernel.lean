import AngularIncidence

/-!
# The nonlinear angular matrix on the support disk

Class C, Lemma 5.8. Continuous k up to 2N/e, support radius 1/4.
The angular matrix contains the full solution of the volume equation.
Its two-sided square sum is bounded, including all evanescent indices.
The identification of this normalization of the matrix with a given
physical measurement is a separate step.
-/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Helmholtz.Optimality.AngularParity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

abbrev Field {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℂ 2 μ

def area {X : Type*} [MeasurableSpace X] (μ : Measure X) :=
  (μ Set.univ).toReal

theorem area_nonneg : 0 ≤ area μ := ENNReal.toReal_nonneg

theorem norm_sq_bound {u : Field μ} {D : ℝ} (h : ∀ᵐ x ∂μ, ‖u x‖^2 ≤ D) :
    ‖u‖^2 ≤ area μ * D := by
  calc
    _ = ‖inner ℂ u u‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ‖∫ x, inner ℂ (u x) (u x) ∂μ‖ := by rw [MeasureTheory.L2.inner_def]
    _ ≤ ∫ x, ‖inner ℂ (u x) (u x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : X, D ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        (integrable_const _) ?_
      filter_upwards [h] with x hx
      exact (norm_inner_le_norm _ _).trans (by simpa only [pow_two] using hx)
    _ = _ := by rw [integral_const] <;> rfl

/-- L² rotation of each angular field. All identities hold almost
everywhere. No point evaluation of an L² class is treated as continuous. -/
theorem rotate_incident {N : ℕ} {k : ℝ} {p : X → ℂ} {R : X → X}
    (hR : MeasurePreserving R μ μ)
    (hp : ∀ᵐ x ∂μ, p (R x) = p x * turn (-(Real.pi/N)))
    {U : Operator (Field μ)} (hU : ∀ v, ∀ᵐ x ∂μ, U v x = v (R x))
    {f : ℤ → Field μ} (hf : ∀ j, ∀ᵐ x ∂μ, f j x = incident k (p x) j)
    (j : ℤ) : U (f j) = rootPhase N j • f j := by
  apply Lp.ext
  filter_upwards [hU (f j),hR.quasiMeasurePreserving.ae (hf j),hp,hf j,
    Lp.coeFn_smul (rootPhase N j) (f j)] with x hx hr hp' ht hs
  change f j (R x) = incident k (p (R x)) j at hr
  rw [hx,hr,hp',incident_rotation,hs]
  change _ = rootPhase N j * f j x
  rw [ht]

/-- Anti-periodicity of the real contrast swaps the two multiplication
operators. The signs are implemented at the function level. -/
def signedValue (q : X → ℝ) (s : Bool) (x : X) : ℂ :=
  if s then -(q x : ℂ) else (q x : ℂ)

theorem rotate_contrast {R : X → X}
    {q : X → ℝ} (hq : ∀ᵐ x ∂μ, q (R x) = -q x)
    (hR : MeasurePreserving R μ μ)
    {U : Operator (Field μ)} (hU : ∀ v, ∀ᵐ x ∂μ, U v x = v (R x))
    {M : Bool → Operator (Field μ)}
    (hM : ∀ s v, ∀ᵐ x ∂μ, M s v x = signedValue q s x * v x)
    (s : Bool) (v : Field μ) : U (M s v) = M (!s) (U v) := by
  apply Lp.ext
  filter_upwards [hU (M s v),hR.quasiMeasurePreserving.ae (hM s v),
    hq,hM (!s) (U v),hU v] with x hx hr hq' hm hv
  change M s v (R x) = signedValue q s (R x) * v (R x) at hr
  rw [hx,hr,hm,hv]
  cases s <;> simp [signedValue,hq']

/-- Explicit sufficient condition for the free Green operator. The
kernel may be singular on the diagonal. Only measurability and the
given L² representative of its integral are used in this identity. -/
theorem rotate_green {R : X → X} (hR : MeasurePreserving R μ μ)
    {U : Operator (Field μ)} (hU : ∀ v, ∀ᵐ x ∂μ, U v x = v (R x))
    {G : Operator (Field μ)} {g : X → X → ℂ}
    (hG : ∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, g x y * v y ∂μ)
    (hg : ∀ x, AEStronglyMeasurable (g x) μ)
    (hrot : ∀ x y, g (R x) (R y) = g x y)
    (v : Field μ) : U (G v) = G (U v) := by
  apply Lp.ext
  filter_upwards [hU (G v),hR.quasiMeasurePreserving.ae (hG v),hG (U v)] with x hx hr he
  change G v (R x) = ∫ y, g (R x) y * v y ∂μ at hr
  rw [hx,hr,he]
  have hm : AEStronglyMeasurable (fun y => g (R x) y * v y) (Measure.map R μ) := by
    rw [hR.map_eq]
    exact (hg _).mul (Lp.aestronglyMeasurable v)
  have ht := integral_map hR.measurable.aemeasurable hm
  rw [hR.map_eq] at ht
  rw [ht]
  apply integral_congr_ae
  filter_upwards [hU v] with y hy
  simp only [hrot,hy]

theorem rotate_unitary {R : X → X} (hR : MeasurePreserving R μ μ)
    {U : Operator (Field μ)} (hU : ∀ v, ∀ᵐ x ∂μ, U v x = v (R x))
    (v w : Field μ) : inner ℂ (U v) (U w) = inner ℂ v w := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  have hm : AEStronglyMeasurable (fun y => inner ℂ (v y) (w y)) (Measure.map R μ) := by
    rw [hR.map_eq]
    exact (Lp.aestronglyMeasurable v).inner (Lp.aestronglyMeasurable w)
  have ht := integral_map hR.measurable.aemeasurable hm
  rw [hR.map_eq] at ht
  rw [ht]
  apply integral_congr_ae
  filter_upwards [hU v,hU w] with x hv hw
  rw [hv,hw]

/-- A radial Helmholtz kernel has precisely the two-point invariance
needed in rotate_green. This statement includes coincident points. -/
theorem radial_green {R : X → X} {p : X → ℂ} {t : ℝ}
    (hp : ∀ x, p (R x) = p x * turn t) (K : ℝ → ℂ) (x y : X) :
    K ‖p (R x) - p (R y)‖ = K ‖p x - p y‖ := by
  rw [hp,hp,← sub_mul,norm_mul,turn_unit,mul_one]

def squareSum (D : ℤ → ℤ → ℂ) : ℝ := ∑' i, ∑' j, ‖D i j‖^2

def SquareFinite (D : ℤ → ℤ → ℂ) : Prop :=
  (∀ i, Summable (fun j => ‖D i j‖^2)) ∧
  Summable (fun i => ∑' j, ‖D i j‖^2)

theorem sum_matrix {D : ℤ → ℤ → ℂ} {A : ℝ}
    (h : ∀ i j, ‖D i j‖^2 ≤ A^2 * majorant i * majorant j) :
    SquareFinite D ∧ squareSum D ≤ (A * totalWeight)^2 := by
  have hi (i : ℤ) : Summable (fun j => ‖D i j‖^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (h i)
      (majorant_summable.mul_left (A^2*majorant i))
  have hb (i : ℤ) : (∑' j, ‖D i j‖^2) ≤ A^2 * majorant i * totalWeight := by
    have hh := (hi i).tsum_le_tsum (h i) (majorant_summable.mul_left (A^2*majorant i))
    rw [tsum_mul_left] at hh
    exact hh
  have hs := (majorant_summable.mul_left (A^2)).mul_right totalWeight
  have ho : Summable (fun i => ∑' j, ‖D i j‖^2) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => sq_nonneg _)) hb hs
  refine ⟨⟨hi,ho⟩,(ho.tsum_le_tsum hb hs).trans_eq ?_⟩
  rw [tsum_mul_right,tsum_mul_left]
  unfold totalWeight
  ring

theorem incident_l2 {N : ℕ} (hN : 4 ≤ N) {k : ℝ}
    (hk : 0 ≤ k) (hK : k ≤ 2*N/Real.exp 1)
    {p : X → ℂ} (hp : ∀ x, ‖p x‖ ≤ 1/4)
    {f : ℤ → Field μ} (hf : ∀ j, ∀ᵐ x ∂μ, f j x = incident k (p x) j) (i : ℤ) :
    ‖f i‖^2 ≤ area μ * (prefactor k^2 * majorant i) ∧
    (N ≤ 2*i.natAbs →
      ‖f i‖^2 ≤ area μ * ((prefactor k * decay N)^2 * majorant i)) := by
  constructor
  · apply norm_sq_bound
    filter_upwards [hf i] with x hx
    rw [hx]
    exact all_columns hk (hp x) i
  · intro hi
    apply norm_sq_bound
    filter_upwards [hf i] with x hx
    rw [hx]
    exact high_columns hN hk hK (hp x) i hi

theorem pair_bound {N : ℕ} (hN : 4 ≤ N) {k : ℝ}
    (hk : 0 ≤ k) (hK : k ≤ 2*N/Real.exp 1)
    {p : X → ℂ} (hp : ∀ x, ‖p x‖ ≤ 1/4)
    {f : ℤ → Field μ} (hf : ∀ j, ∀ᵐ x ∂μ, f j x = incident k (p x) j) (i j : ℤ)
    (h : N ≤ 2*i.natAbs ∨ N ≤ 2*j.natAbs) :
    ‖f i‖^2 * ‖f j‖^2 ≤
      (area μ * prefactor k^2 * decay N)^2 * majorant i * majorant j := by
  have hi := incident_l2 hN hk hK hp hf i
  have hj := incident_l2 hN hk hK hp hf j
  rcases h with h|h
  · exact (mul_le_mul (hi.2 h) hj.1 (sq_nonneg _) ((sq_nonneg _).trans (hi.2 h))).trans_eq
      (by ring)
  · exact (mul_le_mul hi.1 (hj.2 h) (sq_nonneg _) ((sq_nonneg _).trans hi.1)).trans_eq
      (by ring)

/-- For actual L² columns of the two volume equations. The assumptions
on G and M concern only the free kernel and the coefficient multipliers.
The real frequency cutoff is unrelated to the integer indices i and j. -/
theorem full_matrix {N : ℕ} (hN : 4 ≤ N) {k : ℝ}
    (hk : 0 ≤ k) (hK : k ≤ 2*N/Real.exp 1)
    {p : X → ℂ} (hp : ∀ x, ‖p x‖ ≤ 1/4)
    {R : X → X} (hR : MeasurePreserving R μ μ)
    (hrot : ∀ x, p (R x) = p x * turn (-(Real.pi/N)))
    {q : X → ℝ} (hq : ∀ᵐ x ∂μ, q (R x) = -q x)
    {U : Operator (Field μ)} (hU : ∀ v, ∀ᵐ x ∂μ, U v x = v (R x))
    {G : Operator (Field μ)} {K : ℝ → ℂ}
    (hrep : ∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, K ‖p x-p y‖ * v y ∂μ)
    (hker : ∀ x, AEStronglyMeasurable (fun y => K ‖p x-p y‖) μ)
    {M : Bool → Operator (Field μ)}
    (hmul : ∀ s v, ∀ᵐ x ∂μ, M s v x = signedValue q s x * v x)
    {a : ℝ} (hM : ∀ s, ‖M s‖ ≤ a) (hG : ‖G‖*a ≤ 1/2)
    {f : ℤ → Field μ} (hf : ∀ j, ∀ᵐ x ∂μ, f j x = incident k (p x) j)
    {u : Bool → ℤ → Field μ} (heq : Equation G f M u) (lam : ℂ) :
    SquareFinite (difference lam f M u) ∧
      squareSum (difference lam f M u) ≤
        (4*‖lam‖*a * (area μ * prefactor k^2 * decay N) * totalWeight)^2 := by
  have hu := rotate_unitary hR hU
  have hg := rotate_green (g := fun x y => K ‖p x-p y‖) hR hU hrep hker
    (radial_green hrot K)
  have hm := rotate_contrast hq hR hU hmul
  have hi := rotate_incident hR (Filter.Eventually.of_forall hrot) hU hf
  apply sum_matrix
  intro i j
  by_cases hz : difference lam f M u i j = 0
  · have h₁ := majorant_pos i
    have h₂ := majorant_pos j
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hparity := full_parity (by omega : 0 < N) heq (unique_small hM hG)
    hu hg hm hi lam i j hz
  have hpair := pair_bound hN hk hK hp hf i j hparity.2
  refine (pow_le_pow_left₀ (norm_nonneg _) (difference_bound heq hM hG lam i j) 2).trans ?_
  calc
    _ = (4*‖lam‖*a)^2 * (‖f i‖^2 * ‖f j‖^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpair (sq_nonneg _)).trans_eq (by ring)

#print axioms area_nonneg
#print axioms norm_sq_bound
#print axioms rotate_incident
#print axioms rotate_contrast
#print axioms rotate_green
#print axioms rotate_unitary
#print axioms radial_green
#print axioms sum_matrix
#print axioms incident_l2
#print axioms pair_bound
#print axioms full_matrix

end Helmholtz.Optimality.AngularParity
end
