import InxMirror

/-!
TeX 482–490 and 1459. The free jump is enough to prove equality of
the integrated row energies for the adjoint and the transpose at a
real medium. The integration measure on the row is dθ, not the
probability measure dθ/(2π) used for the synthesis operator.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Simple.CircularData Helmholtz.Concentration

variable {ν : Measure Plane} [IsFiniteMeasure ν]

theorem couple_add (x y z : Field ν) :
    couple x (y+z) = couple x y + couple x z := inner_add_right _ _ _

theorem couple_bar (x y : Field ν) : couple (barField x) (barField y) = conj (couple x y) := by
  rw [couple_symm (barField x) (barField y),couple,bar_involution,couple,inner_conj_symm]

theorem couple_swap_bar (x y : Field ν) :
    ‖couple (barField x) y‖ = ‖couple x (barField y)‖ := by
  have he := couple_bar x (barField y)
  rw [bar_involution] at he
  rw [he,Complex.norm_conj]

theorem real_mult {a : Field ν} {A : EndField ν} (ha : Multiplies a A)
    (hr : barField a = a) (x : Field ν) : barField (A x) = A (barField x) := by
  apply Lp.ext
  have hre := bar_point a
  rw [hr] at hre
  filter_upwards [bar_point (A x),ha x,ha (barField x),bar_point x,hre]
    with z hz he h₀ hx hv
  rw [hz,he,h₀,hx,map_mul,← hv]

theorem real_form {a : Field ν} {A : EndField ν} (ha : Multiplies a A)
    (hr : barField a = a) (x : Field ν) : (inner ℂ (A x) x).im = 0 := by
  have he : inner ℂ (A x) x = inner ℂ x (A x) := by
    calc
      _ = couple (barField (A x)) x := by rw [couple,bar_involution]
      _ = couple x (A (barField x)) := by rw [real_mult ha hr,couple_symm]
      _ = couple (barField x) (A x) := symmetric_multiplier ha x (barField x)
      _ = _ := by rw [couple,bar_involution]
  have hc : conj (inner ℂ (A x) x) = inner ℂ (A x) x := by
    rw [inner_conj_symm,← he]
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  linarith

/-- The transposed incident-wave correction acts on an arbitrary
spatial probe. This gives the volume factorization without surjectivity
or invertibility assumptions on the scattering operator. -/
def back (k : ℝ) (G A S : EndField ν) (x : Field ν) :=
  x + (k:ℂ)^2 • A (G x + S (G x))

def full (G S : EndField ν) : EndField ν := (1+S).comp G

theorem back_green {k : ℝ} {G A S : EndField ν} (hs : VolumeEquation k G A S)
    (x : Field ν) : G (back k G A S x) = full G S x := by
  change G (back k G A S x) = G x + S (G x)
  rw [back,map_add,map_smul,← hs (G x)]

theorem transpose_push {k : ℝ} {G A S : EndField ν} (hg : Reciprocal G)
    (ha : Reciprocal A) (hs : VolumeEquation k G A S) (f x : Field ν) :
    couple (f+S f) x = couple f (back k G A S x) := by
  let z := back k G A S x
  let u := f + S f
  have hx : x = z - (k:ℂ)^2 • A (G z) := by
    have he : G z = G x + S (G x) := back_green hs x
    rw [he]
    unfold z back
    rw [add_sub_cancel_right]
  have hf : f = u - (k:ℂ)^2 • G (A u) := by
    unfold u
    rw [← hs f,add_sub_cancel_right]
  calc
    _ = couple u (z - (k:ℂ)^2 • A (G z)) := by rw [← hx]
    _ = couple z (u - (k:ℂ)^2 • G (A u)) := by
      rw [couple_sub,couple_sub,couple_scale,couple_scale,couple_symm u z,
        ha u (G z),couple_symm (G z) (A u),hg (A u) z]
    _ = couple f z := by rw [← hf,couple_symm]

theorem full_reciprocal {k : ℝ} {G A S : EndField ν} (hg : Reciprocal G)
    (ha : Reciprocal A) (hs : VolumeEquation k G A S) :
    Reciprocal (full G S) := by
  intro x y
  calc
    _ = couple (G y + S (G y)) x := couple_symm _ _
    _ = couple (G y) (back k G A S x) := transpose_push hg ha hs _ _
    _ = couple y (G (back k G A S x)) := by
      rw [couple_symm,hg (back k G A S x) y]
    _ = _ := by rw [back_green hs]

theorem diagonal_real_structure {G : EndField ν} (hg : Reciprocal G) (x : Field ν) :
    inner ℂ (barField x) (G (barField x)) = inner ℂ x (G x) := by
  change couple x (G (barField x)) = _
  rw [hg x (barField x),couple,bar_involution]

theorem flux_identity {k : ℝ} {G A S : EndField ν} {a : Field ν} (ha : Multiplies a A)
    (hr : barField a = a) (hs : VolumeEquation k G A S) (x : Field ν) :
    (inner ℂ (back k G A S x) (G (back k G A S x))).im =
      (inner ℂ x (full G S x)).im := by
  rw [back_green hs]
  change (inner ℂ (x + (k:ℂ)^2 • A (full G S x)) (full G S x)).im = _
  rw [inner_add_left,inner_smul_left]
  simp [Complex.mul_im,real_form ha hr,pow_two]

/-- Scalar free jump for the physical free kernel and the negative
plane wave on the support of ν. The factor 8π is for full arc measure. -/
def FreeFlux (k : ℝ) (G : EndField ν) : Prop :=
  ∀ x, (∫ t, ‖couple (outgoing ν k t) x‖^2 ∂angles) =
    8 * π * (inner ℂ x (G x)).im

theorem free_bar_flux {k : ℝ} {G : EndField ν} (hg : Reciprocal G)
    (hj : FreeFlux k G) (x : Field ν) :
    (∫ t, ‖couple (barField (outgoing ν k t)) x‖^2 ∂angles) =
    8 * π * (inner ℂ x (G x)).im := by
  simp_rw [couple_swap_bar]
  rw [hj,diagonal_real_structure hg]

theorem volume_flux {k : ℝ} {G A S : EndField ν} {a : Field ν}
    (hg : Reciprocal G) (hj : FreeFlux k G)
    (ha : Multiplies a A) (hr : barField a = a) (hs : VolumeEquation k G A S)
    (x : Field ν) :
    (∫ t, ‖couple (outgoing ν k t + S (outgoing ν k t)) x‖^2 ∂angles) =
      8 * π * (inner ℂ x (full G S x)).im := by
  simp_rw [transpose_push hg (symmetric_multiplier ha) hs]
  rw [hj,flux_identity ha hr hs]

theorem adjoint_flux {k : ℝ} {G A S : EndField ν} {a : Field ν}
    (hg : Reciprocal G) (hj : FreeFlux k G)
    (ha : Multiplies a A) (hr : barField a = a) (hs : VolumeEquation k G A S)
    (x : Field ν) :
    (∫ t, ‖couple (barField (barField (outgoing ν k t) + S (barField (outgoing ν k t)))) x‖^2
      ∂angles) = 8 * π * (inner ℂ x (full G S x)).im := by
  simp_rw [couple_swap_bar,transpose_push hg (symmetric_multiplier ha) hs]
  rw [free_bar_flux hg hj,flux_identity ha hr hs,
    diagonal_real_structure (full_reciprocal hg (symmetric_multiplier ha) hs)]

/-- No point-source covariance identity is used. The row probe x
may be a corrected column from an entirely different medium. -/
theorem row_energy {k : ℝ} {G A S : EndField ν} {a : Field ν}
    (hg : Reciprocal G) (hj : FreeFlux k G)
    (ha : Multiplies a A) (hr : barField a = a) (hs : VolumeEquation k G A S)
    (x : Field ν) :
    (∫ t, ‖inner ℂ (barField (outgoing ν k t) + S (barField (outgoing ν k t))) x‖^2
      ∂angles) =
    (∫ t, ‖couple (outgoing ν k t + S (outgoing ν k t)) x‖^2 ∂angles) := by
  have he := adjoint_flux hg hj ha hr hs x
  simp_rw [couple,bar_involution] at he
  exact he.trans (volume_flux hg hj ha hr hs x).symm

#print axioms couple_add
#print axioms couple_bar
#print axioms couple_swap_bar
#print axioms real_mult
#print axioms real_form
#print axioms back_green
#print axioms transpose_push
#print axioms full_reciprocal
#print axioms diagonal_real_structure
#print axioms flux_identity
#print axioms free_bar_flux
#print axioms volume_flux
#print axioms adjoint_flux
#print axioms row_energy

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
