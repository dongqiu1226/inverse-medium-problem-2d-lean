import AngularKernel

/-!
# Fixed angular densities and the actual two-angle kernel

Class C, Lemma 5.8. The two basis vectors on the full circle have
normalization (2π)^{-1/2}. Their product produces the factor 1/(2π).
All Hilbert space integrals here are over the *continuous* incident and
observation directions. The free far-field coefficient used below is
exp(iπ/4) k² / sqrt(8πk).
-/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Helmholtz.Optimality.AngularParity

def arc : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))

def angular (j : ℤ) (t : ℝ) := turn ((j:ℝ)*t)

def farConstant (k : ℝ) : ℂ :=
  turn (Real.pi/4) * (k:ℂ)^2 / (Real.sqrt (8*Real.pi*k) : ℂ)

def normalized (c : ℂ) : ℂ := c / ((2*Real.pi:ℝ) : ℂ)

theorem far_norm (k : ℝ) :
    ‖normalized (farConstant k)‖ = (k^2/Real.sqrt (8*Real.pi*k)) / (2*Real.pi) := by
  unfold normalized farConstant
  rw [norm_div,norm_div,norm_mul,turn_unit,one_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_real,Real.norm_of_nonneg (by positivity)]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def column (u : ℝ → V) (j : ℤ) : V := ∫ t, angular j t • u t ∂arc

def columnsIntegrable (u : ℝ → V) : Prop := ∀ j, Integrable (fun t => angular j t • u t) arc

theorem columns_of_integrable {u : ℝ → V} (h : Integrable u arc) : columnsIntegrable u := by
  intro j
  have ha : Continuous (angular j) := by unfold angular turn; fun_prop
  refine h.norm.mono' (ha.aestronglyMeasurable.smul h.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_smul,angular,turn_unit,one_mul]

theorem integrate_linear {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] (T : V →L[ℂ] W) {u : ℝ → V} (hu : Integrable u arc) :
    (∫ t, T (u t) ∂arc) = T (∫ t, u t ∂arc) := by
  first
  | exact T.integral_comp_comm hu
  | exact (T.integral_comp_comm hu).symm

theorem integrate_inner_right (x : V) {u : ℝ → V} (hu : Integrable u arc) :
    (∫ t, inner ℂ x (u t) ∂arc) = inner ℂ x (∫ t, u t ∂arc) :=
  integrate_linear (innerSL ℂ x) hu

theorem integrate_inner_left (x : V) {u : ℝ → V} (hu : Integrable u arc) :
    (∫ t, inner ℂ (u t) x ∂arc) = inner ℂ (∫ t, u t ∂arc) x := by
  calc
    _ = ∫ t, conj (inner ℂ x (u t)) ∂arc := by simp only [inner_conj_symm]
    _ = _ := by rw [integral_conj,integrate_inner_right x hu,inner_conj_symm]

/-- Integrating the full volume equation commutes with each fixed
density. No covariance of the scattered field has been postulated. -/
theorem column_equation {G : Operator V} {f : ℝ → V} {M : Bool → Operator V}
    {u : Bool → ℝ → V} (hf : Integrable f arc) (hu : ∀ s, Integrable (u s) arc)
    (heq : ∀ s, ∀ᵐ t ∂arc, u s t = f t + G (M s (u s t))) :
    Equation G (column f) M (fun s => column (u s)) := by
  intro s j
  let T := G.comp (M s)
  have hf' := columns_of_integrable hf j
  have hu' := columns_of_integrable (hu s) j
  have ht : Integrable (fun t => T (angular j t • u s t)) arc :=
    T.integrable_comp hu'
  unfold column
  calc
    _ = ∫ t, angular j t • f t + T (angular j t • u s t) ∂arc := by
      apply integral_congr_ae
      filter_upwards [heq s] with t h
      exact (congrArg (fun y => angular j t • y) h).trans
        (by rw [smul_add,map_smul] <;> rfl)
    _ = _ := by rw [integral_add hf' ht,integrate_linear T hu'] <;> rfl

def angularKernel (c : ℂ) (f : ℝ → V) (M : Bool → Operator V)
    (u : Bool → ℝ → V) (s : Bool) (β α : ℝ) : ℂ :=
  c * inner ℂ (f β) (M s (u s α))

def coefficient (F : ℝ → ℝ → ℂ) (i j : ℤ) : ℂ :=
  normalized (∫ β, conj (angular i β) * (∫ α, angular j α * F β α ∂arc) ∂arc)

/-- Integrate in the physical incident variable *first*. -/
theorem first_angle (c : ℂ) (f : ℝ → V) (M : Bool → Operator V)
    {u : Bool → ℝ → V} (hu : ∀ s, Integrable (u s) arc)
    (s : Bool) (j : ℤ) (β : ℝ) :
    (∫ α, angular j α * angularKernel c f M u s β α ∂arc) =
      c * inner ℂ (f β) (M s (column (u s) j)) := by
  have hj := columns_of_integrable (hu s) j
  have hm : Integrable (fun t => M s (angular j t • u s t)) arc := (M s).integrable_comp hj
  have he : (fun α => angular j α * angularKernel c f M u s β α) =
      fun α => c * inner ℂ (f β) (M s (angular j α • u s α)) := by
    funext α
    rw [angularKernel,map_smul,inner_smul_right]
    ring
  rw [he,integral_const_mul,integrate_inner_right (f β) hm,integrate_linear (M s) hj] <;> rfl

theorem two_angles (c : ℂ) {f : ℝ → V} (hf : Integrable f arc) (M : Bool → Operator V)
    {u : Bool → ℝ → V} (hu : ∀ s, Integrable (u s) arc)
    (s : Bool) (i j : ℤ) :
    coefficient (angularKernel c f M u s) i j =
      entry (normalized c) (column f) M (fun s => column (u s)) s i j := by
  let w := M s (column (u s) j)
  have he : (fun β => conj (angular i β) *
      (∫ α, angular j α * angularKernel c f M u s β α ∂arc)) =
      fun β => c * inner ℂ (angular i β • f β) w := by
    funext β
    rw [first_angle c f M hu,inner_smul_left]
    unfold w
    ring
  rw [coefficient,he,integral_const_mul,integrate_inner_left w (columns_of_integrable hf i)]
  change normalized (c * inner ℂ (column f i) w) = normalized c * inner ℂ (column f i) w
  unfold normalized
  ring

def measuredDifference (c : ℂ) (f : ℝ → V) (M : Bool → Operator V) (u : Bool → ℝ → V)
    (i j : ℤ) : ℂ :=
  coefficient (angularKernel c f M u false) i j -
    coefficient (angularKernel c f M u true) i j

theorem measured_eq (c : ℂ) {f : ℝ → V} (hf : Integrable f arc) (M : Bool → Operator V)
    {u : Bool → ℝ → V} (hu : ∀ s, Integrable (u s) arc) :
    measuredDifference c f M u =
      difference (normalized c) (column f) M (fun s => column (u s)) := by
  funext i j
  rw [measuredDifference,two_angles c hf M hu,two_angles c hf M hu] <;> rfl

/-- The anti-periodicity check includes the origin. The radial profile
may contain the normalization of the cutoff and the real amplitude. -/
def mode (N : ℕ) (A : ℝ → ℝ) (p : ℂ) : ℝ :=
  A ‖p‖ * ((p / (‖p‖:ℂ))^N).re

theorem turn_power (N : ℕ) (hN : 0 < N) :
    (turn (-(Real.pi/N)))^N = -1 := by
  unfold turn
  rw [← Complex.exp_nat_mul]
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (N:ℂ) * (((-(Real.pi/N):ℝ):ℂ)*Complex.I) = -((Real.pi:ℂ)*Complex.I) := by
    push_cast
    field_simp
  rw [he,Complex.exp_neg,Complex.exp_pi_mul_I]
  norm_num

theorem mode_rotation {N : ℕ} (hN : 0 < N) (A : ℝ → ℝ) (p : ℂ) :
    mode N A (p*turn (-(Real.pi/N))) = -mode N A p := by
  unfold mode
  rw [norm_mul,turn_unit,mul_one,mul_div_right_comm,mul_pow,turn_power N hN,mul_neg_one,
    Complex.neg_re,mul_neg]

/-- From the original scale a=B/N^m, with m real. The constants B and
C must be fixed before N and k. This test is sufficient for absorption
at every 0 ≤ k ≤ 2N/e. -/
theorem absorb_real_power {N : ℕ} (hN : 1 ≤ N) {k m B C : ℝ}
    (hK : k ≤ 2*N/Real.exp 1) (hm : 2 ≤ m) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlarge : 2*C*B ≤ N) {G : Operator V} (hG : ‖G‖ ≤ C*k) :
    ‖G‖ * (B / (N:ℝ)^m) ≤ 1/2 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hk : k ≤ (N:ℝ) := hK.trans
    ((le_of_eq (by unfold ratio; ring : 2*(N:ℝ)/Real.exp 1 = ratio*N)).trans
      (mul_le_of_le_one_left hn'.le ratio_lt.le))
  have hp : (N:ℝ)^2 ≤ (N:ℝ)^m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num <;> exact hm)
  have hg := hG.trans (mul_le_mul_of_nonneg_left hk hC)
  rw [← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos hn' _)]
  calc
    _ ≤ C*N*B := mul_le_mul_of_nonneg_right hg hB
    _ ≤ 1/2*(N:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hlarge hn'.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Transfer to the actual integrated angular kernel with the chosen
basis normalization. Required inputs include the free kernel, its bound,
and the representation of the incident columns in the local L² space.
The square sum is the angular matrix energy, prior to Parseval. -/
theorem kernel_estimate {N : ℕ} (hN : 4 ≤ N) {k : ℝ}
    (hk : 0 ≤ k) (hK : k ≤ 2*N/Real.exp 1)
    {p : X → ℂ} (hp : ∀ x, ‖p x‖ ≤ 1/4)
    {R : X → X} (hR : MeasurePreserving R μ μ)
    (hrot : ∀ x, p (R x) = p x * turn (-(Real.pi/N)))
    (A : ℝ → ℝ)
    {U : Operator (Field μ)} (hU : ∀ v, ∀ᵐ x ∂μ, U v x = v (R x))
    {G : Operator (Field μ)} {K : ℝ → ℂ}
    (hrep : ∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, K ‖p x-p y‖ * v y ∂μ)
    (hker : ∀ x, AEStronglyMeasurable (fun y => K ‖p x-p y‖) μ)
    {M : Bool → Operator (Field μ)}
    (hmul : ∀ s v, ∀ᵐ x ∂μ, M s v x = signedValue (fun z => mode N A (p z)) s x * v x)
    {a : ℝ} (hM : ∀ s, ‖M s‖ ≤ a) (hG : ‖G‖*a ≤ 1/2)
    {f : ℝ → Field μ} {u : Bool → ℝ → Field μ}
    (hf : Integrable f arc) (hu : ∀ s, Integrable (u s) arc)
    (hcol : ∀ j, ∀ᵐ x ∂μ, column f j x = incident k (p x) j)
    (heq : ∀ s, ∀ᵐ t ∂arc, u s t = f t + G (M s (u s t))) :
    let D := measuredDifference (farConstant k) f M u
    SquareFinite D ∧
      squareSum D ≤
        (4*((k^2 / Real.sqrt (8*Real.pi*k))/(2*Real.pi))*a *
          (area μ * prefactor k^2 * decay N) * totalWeight)^2 := by
  have hq : ∀ᵐ x ∂μ, mode N A (p (R x)) = -mode N A (p x) :=
    Filter.Eventually.of_forall fun x => by rw [hrot,mode_rotation (by omega : 0 < N)]
  have h := full_matrix hN hk hK hp hR hrot (q := fun x => mode N A (p x))
    hq hU (K := K) hrep hker hmul hM hG hcol (column_equation hf hu heq)
    (normalized (farConstant k))
  rw [far_norm] at h
  dsimp only
  rw [measured_eq _ hf M hu]
  exact h

#print axioms far_norm
#print axioms columns_of_integrable
#print axioms integrate_linear
#print axioms integrate_inner_right
#print axioms integrate_inner_left
#print axioms column_equation
#print axioms first_angle
#print axioms two_angles
#print axioms measured_eq
#print axioms turn_power
#print axioms mode_rotation
#print axioms absorb_real_power
#print axioms kernel_estimate

end Helmholtz.Optimality.AngularParity
end
