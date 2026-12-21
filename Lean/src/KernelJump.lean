import RadiationFields

/-!
# Free Hankel jump on local and angular kernels

Class C, normalization in lines 2281–2285 and 2491–2503.
For the circle with arc length the plane-wave correlation is 2π J₀.
The free inverse is k² times the outgoing fundamental solution.
This file compares integral kernels on a dense set of test fields and
extends the jump by continuity in the actual product L² space.

The phase correlation and the representation of the two continuous
operators by Hankel kernels on test fields remain explicit inputs.
They are not assigned external status here.
-/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Helmholtz.Instability.FirstBorn.Kernels
open Radiation

def alpha (k : ℝ) : ℂ := (Real.sqrt (2 * Real.pi / k) : ℂ) *
  Complex.exp (-((Real.pi : ℂ) / 4 * Complex.I))

def beta (k : ℝ) : ℂ := (Real.sqrt (8 * Real.pi * k) : ℂ)⁻¹ *
  Complex.exp ((Real.pi : ℂ) / 4 * Complex.I)

def scale (k : ℝ) : ℂ := (k : ℂ)^2 * (Complex.I / (4 * (Real.pi : ℂ)))

/-- The sign is fixed by the incoming and outgoing phases of the text. -/
theorem quarter_phase :
    Complex.exp ((Real.pi : ℂ) / 4 * Complex.I) =
      Complex.exp (-((Real.pi : ℂ) / 4 * Complex.I)) * Complex.I := by
  let z := (Real.pi : ℂ) / 4 * Complex.I
  calc
    Complex.exp z = Complex.exp (-z + (Real.pi : ℂ) / 2 * Complex.I) :=
      congrArg Complex.exp (by unfold z; ring)
    _ = Complex.exp (-z) * Complex.I := by rw [Complex.exp_add, Complex.exp_pi_div_two_mul_I]

theorem alpha_ne_zero {k : ℝ} (hk : 0 < k) : alpha k ≠ 0 := by
  have hp := Real.pi_pos
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)

theorem beta_factor {k : ℝ} (hk : 0 < k) :
    beta k = alpha k * (Complex.I / (4 * (Real.pi : ℂ))) := by
  have hp := Real.pi_pos
  have he : Real.sqrt (8 * Real.pi * k) * Real.sqrt (2 * Real.pi / k) = 4 * Real.pi := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 8 * Real.pi * k),
      show 8 * Real.pi * k * (2 * Real.pi / k) = (4 * Real.pi)^2 by field_simp <;> ring,
      Real.sqrt_sq (by positivity)]
  have hc := congrArg Complex.ofReal he
  push_cast at hc
  have ha : (Real.sqrt (8 * Real.pi * k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hb : (Real.sqrt (2 * Real.pi / k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hi : (Real.sqrt (8 * Real.pi * k) : ℂ)⁻¹ =
      (Real.sqrt (2 * Real.pi / k) : ℂ) / (4 * (Real.pi : ℂ)) := by
    rw [← hc]
    field_simp
    rw [mul_comm Real.pi (2 : ℝ), div_self hb]
  rw [beta, alpha, quarter_phase, hi]
  ring

theorem farfield_scale {k : ℝ} (hk : 0 < k) :
    (alpha k)⁻¹ * (k : ℂ)^2 * beta k = scale k := by
  rw [beta_factor hk, scale]
  have ha := alpha_ne_zero hk
  calc
    _ = ((alpha k)⁻¹ * alpha k) * ((k : ℂ)^2 * (Complex.I / (4 * (Real.pi : ℂ)))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ ha, one_mul]

def outgoingKernel (k j y : ℝ) : ℂ :=
  (k : ℂ)^2 * (Complex.I/4) * ((j : ℂ) + Complex.I*(y : ℂ))

def incomingKernel (k j y : ℝ) : ℂ :=
  (k : ℂ)^2 * (-Complex.I/4) * ((j : ℂ) - Complex.I*(y : ℂ))

/-- The entire Y₀ contribution disappears pointwise prior to integration. -/
theorem point_jump (k j y : ℝ) :
    outgoingKernel k j y - incomingKernel k j y =
      scale k * (2 * (Real.pi : ℂ) * (j : ℂ)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold outgoingKernel incomingKernel scale
  field_simp <;> ring

theorem column_scale (k : ℝ) (w x : ℂ) :
    (k^2 : ℝ) • (w * (Complex.I / (4 * (Real.pi : ℂ)) * x)) =
      w * (scale k * x) := by
  rw [Algebra.smul_def]
  change ((k^2 : ℝ) : ℂ) * _ = _
  rw [Complex.ofReal_pow, scale]
  ring

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    {μ : Measure Z} {ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def joined (k : ℝ) (w : Z → Ω → ℂ) (z : Z) (v : Z → ℂ) (a : Ω) (x : Z) : ℂ :=
  w z a * (scale k * (conj (w x a) * v x))

/-- Fix the output location z and one incident column. Fubini reverses
the two integrations. The singular pieces are combined on the spatial
side only after establishing integrability of each one. -/
theorem column_jump (k : ℝ) (w : Z → Ω → ℂ) (j y : Z → Z → ℝ)
    (z : Z) (v : Z → ℂ)
    (hj : ∀ᵐ x ∂μ, (∫ a, w z a * conj (w x a) ∂ν) =
      2 * (Real.pi : ℂ) * (j z x : ℂ))
    (ho : Integrable (fun x => outgoingKernel k (j z x) (y z x) * v x) μ)
    (hi : Integrable (fun x => incomingKernel k (j z x) (y z x) * v x) μ)
    (hm : Integrable (Function.uncurry (joined k w z v)) (ν.prod μ)) :
    (∫ x, outgoingKernel k (j z x) (y z x) * v x ∂μ) -
      (∫ x, incomingKernel k (j z x) (y z x) * v x ∂μ) =
    ∫ a, w z a * (scale k * (∫ x, conj (w x a) * v x ∂μ)) ∂ν := by
  calc
    _ = ∫ x, (∫ a, joined k w z v a x ∂ν) ∂μ := by
      rw [← integral_sub ho hi]
      apply integral_congr_ae
      filter_upwards [hj] with x hx
      have he : (fun a => joined k w z v a x) =
          (fun a => (w z a * conj (w x a)) * (scale k * v x)) := by
        funext a
        unfold joined
        ring
      rw [he, integral_mul_const, hx, ← sub_mul, point_jump]
      ring
    _ = ∫ a, (∫ x, joined k w z v a x ∂μ) ∂ν :=
      (integral_integral_swap hm).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with a
      unfold joined
      rw [integral_const_mul, integral_const_mul]

/-- Sufficient domination on bounded test columns. -/
theorem joined_integrable (k : ℝ) (w : Z → Ω → ℂ) (z : Z) (v : Z → ℂ)
    (hw : ∀ x a, ‖w x a‖ = 1) {C : ℝ} (hv : ∀ x, ‖v x‖ ≤ C)
    (hm : AEStronglyMeasurable (Function.uncurry (joined k w z v)) (ν.prod μ)) :
    Integrable (Function.uncurry (joined k w z v)) (ν.prod μ) := by
  refine (integrable_const (‖scale k‖ * C)).mono' hm ?_
  filter_upwards with p
  change ‖w z p.1 * (scale k * (conj (w p.2 p.1) * v p.2))‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, hw, hw, one_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (hv _) (norm_nonneg _)

/-- A Hilbert–Schmidt kernel with one angular input variable. -/
abbrev Columns (μ : Measure Z) (ν : Measure Ω) := Lp ℂ 2 (μ.prod ν)
abbrev Angular (ν : Measure Ω) := Lp ℂ 2 (ν.prod ν)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A]

/-- A kernel-level derivation of the free jump used in Radiation.FreePair.
There are no point-evaluation operators on L². Every formula involving
a representative is under an almost-everywhere quantifier. In the pair
formula q.2 is the incident angle and a is the outgoing angle.
No bounds for a perturbed field enter this theorem. -/
theorem jump_from_kernels (k : ℝ)
    (F Fi : Op (Columns μ ν))
    (pair : Columns μ ν →L[ℝ] Columns μ ν →L[ℝ] Angular ν)
    (ι : Angular ν →L[ℝ] A)
    (R : Columns μ ν →L[ℝ] A →L[ℝ] Columns μ ν)
    (I : Columns μ ν) (w : Z → Ω → ℂ) (j y : Z → Z → ℝ)
    (D : Set (Columns μ ν)) (hD : Dense D)
    (hj : ∀ z, ∀ᵐ x ∂μ, (∫ a, w z a * conj (w x a) ∂ν) =
      2 * (Real.pi : ℂ) * (j z x : ℂ))
    (ha : ∀ h : Angular ν, ∀ᵐ q ∂μ.prod ν,
      R I (ι h) q = ∫ a, w q.1 a * h (a,q.2) ∂ν)
    (kernels : ∀ v ∈ D, ∀ᵐ q ∂μ.prod ν,
      F v q = (∫ x, outgoingKernel k (j q.1 x) (y q.1 x) * v (x,q.2) ∂μ) ∧
      Fi v q = (∫ x, incomingKernel k (j q.1 x) (y q.1 x) * v (x,q.2) ∂μ) ∧
      Integrable (fun x => outgoingKernel k (j q.1 x) (y q.1 x) * v (x,q.2)) μ ∧
      Integrable (fun x => incomingKernel k (j q.1 x) (y q.1 x) * v (x,q.2)) μ ∧
      Integrable (Function.uncurry (joined k w q.1 (fun x => v (x,q.2)))) (ν.prod μ) ∧
      (∀ᵐ a ∂ν, pair I v (a,q.2) =
        Complex.I / (4 * (Real.pi : ℂ)) * (∫ x, conj (w x a) * v (x,q.2) ∂μ))) :
    ∀ v : Columns μ ν, F v - Fi v = R I (flux pair ι k I v) := by
  let B := ((R I).comp ι).comp ((k^2 : ℝ) • pair I)
  have hc : IsClosed {v | (F-Fi) v = B v} :=
    isClosed_eq (F-Fi).continuous B.continuous
  have hs : D ⊆ {v | (F-Fi) v = B v} := by
    intro v hv
    change F v - Fi v = R I (flux pair ι k I v)
    have hscaled : ∀ᵐ q ∂μ.prod ν,
        R I (flux pair ι k I v) q = (k^2 : ℝ) • (R I (ι (pair I v)) q) := by
      rw [flux, map_smul, map_smul]
      exact Lp.coeFn_smul _ _
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (F v) (Fi v), hscaled, ha (pair I v), kernels v hv]
      with q hsub hscale hact hker
    obtain ⟨hfo,hfi,ho,hi,hm,hpair⟩ := hker
    change (F v - Fi v) q = F v q - Fi v q at hsub
    rw [hsub, hfo, hfi, hscale, hact, ← integral_smul]
    refine (column_jump k w j y q.1 (fun x => v (x,q.2)) (hj q.1) ho hi hm).trans ?_
    apply integral_congr_ae
    filter_upwards [hpair] with a hcur
    rw [hcur, column_scale]
  intro v
  exact closure_minimal hs hc (hD v)


#print axioms quarter_phase
#print axioms alpha_ne_zero
#print axioms beta_factor
#print axioms farfield_scale
#print axioms point_jump
#print axioms column_scale
#print axioms column_jump
#print axioms joined_integrable
#print axioms jump_from_kernels

end Helmholtz.Instability.FirstBorn.Kernels
end
