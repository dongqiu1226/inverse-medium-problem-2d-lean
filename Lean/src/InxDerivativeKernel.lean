import InxOddNorm
import InxResponseJet
import InxVolume

/-!
Lemma 6.2, lines 2281–2310. The observation operator tests against the
*bilinear* total field in the opposite direction. The conjugation is
placed inside the Hilbert-space adjoint, then removed in the integral.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Instability.PatchChain
open Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Concentration Helmholtz.AngularHS
open Helmholtz.Optimality.AngularParity (Field)

variable {ν : Measure Plane} [IsFiniteMeasure ν]

abbrev Beam (ν : Measure Plane) := CircleSpace 1 →L[ℂ] Field ν

def backward (u : ℝ → Field ν) (β : ℝ) := barField (u (β-π))

theorem continuous_bar : Continuous (barField (ν := ν)) := by
  have he : Isometry (barField (ν := ν)) := by
    refine Isometry.of_dist_eq (fun x y ↦ ?_)
    have hn : barField (-y) = -barField y := by simpa using bar_scale (-1) y
    rw [dist_eq_norm,dist_eq_norm,sub_eq_add_neg,← hn,← bar_add,bar_norm,sub_eq_add_neg]
  exact he.continuous

theorem continuous_backward {u : ℝ → Field ν} (hu : Continuous u) :
    Continuous (backward u) :=
  continuous_bar.comp (hu.comp (continuous_id.sub continuous_const))

def sourcePair (u : ℝ → Field ν) (Q G : EndField ν) (d : ℕ) (z : Pair) :=
  couple (u z.1) (Q (((G*Q)^(d-1)) (u z.2)))

theorem source_integral (u : ℝ → Field ν) {Q : EndField ν} {q : Field ν}
    (hq : Multiplies q Q) (G : EndField ν) (d : ℕ) (z : Pair) :
    sourcePair u Q G d z =
      ∫ x, u z.1 x * q x * (((G*Q)^(d-1)) (u z.2)) x ∂ν := by
  rw [sourcePair,couple_integral]
  refine integral_congr_ae ?_
  filter_upwards [hq (((G*Q)^(d-1)) (u z.2))] with x hx
  rw [hx,mul_assoc]

theorem source_continuous {u : ℝ → Field ν} (hu : Continuous u)
    (Q G : EndField ν) (d : ℕ) : Continuous (sourcePair u Q G d) := by
  have hv : Continuous (fun z : Pair ↦ Q (((G*Q)^(d-1)) (u z.2))) :=
    Q.continuous.comp (((G*Q)^(d-1)).continuous.comp (hu.comp continuous_snd))
  exact (continuous_bar.comp (hu.comp continuous_fst)).inner hv

def exit (k : ℝ) (W : Beam ν) (Q : EndField ν) :=
  ((alpha k)⁻¹ * farWeight k 0) • ((ContinuousLinearMap.adjoint W).comp Q)

theorem response_kernel {u : ℝ → Field ν} (hu : Continuous u)
    {U W : Beam ν} (hU : Synthesizes 1 u U) (hW : Synthesizes 1 (backward u) W)
    (T : EndField ν) (c : ℂ) :
    IsBoundaryKernel (c • sandwiched W T U)
      (fun β α ↦ c * couple (u (β-π)) (T (u α))) := by
  intro f
  filter_upwards [Lp.coeFn_smul c (sandwiched W T U f),
    adjoint_value (continuous_backward hu) hW (T (U f))] with β h₁ h₂
  change (c • sandwiched W T U f : CircleSpace 1) β = _
  rw [h₁,Pi.smul_apply,smul_eq_mul]
  change c * (ContinuousLinearMap.adjoint W (T (U f))) β = _
  rw [h₂,← ContinuousLinearMap.adjoint_inner_left,hU,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with α
  rw [ContinuousLinearMap.adjoint_inner_left,mul_assoc]
  rfl

theorem jet_factor (k : ℝ) (d : ℕ) (W U : Beam ν) (T Q : EndField ν) :
    (d.factorial:ℝ) • (exit k W Q).comp (T.comp U) =
      ((alpha k)⁻¹ * farWeight k d) • sandwiched W (Q.comp T) U := by
  have hc : (d.factorial:ℂ) * ((alpha k)⁻¹ * farWeight k 0) =
      (alpha k)⁻¹ * farWeight k d := by
    simp only [farWeight,Nat.factorial_zero,Nat.cast_one]
    ring
  ext f : 1
  change (d.factorial:ℝ) • (((alpha k)⁻¹ * farWeight k 0) •
      ContinuousLinearMap.adjoint W (Q (T (U f)))) = _
  erw [← Complex.coe_smul,Complex.ofReal_natCast,smul_smul,hc]
  rfl

/-- Both undifferentiated identities are proved below for the volume model.
The observation is differentiated in operator norm, then realized as a kernel. -/
theorem derivative_kernel {k : ℝ} (G Q : EndField ν) (U : ℝ → Beam ν)
    (S : ℝ → AngularOp) {u : ℝ → Field ν} (hu : Continuous u)
    {W : Beam ν} (hU : Synthesizes 1 u (U 0)) (hW : Synthesizes 1 (backward u) W)
    {O : Set ℝ} (ho : IsOpen O) (h₀ : (0:ℝ) ∈ O)
    (hf : ∀ t ∈ O, U t - U 0 = t • (G*Q).comp (U t))
    (hs : ∀ t ∈ O, S t = S 0 + t • (exit k W Q).comp (U t))
    (d : ℕ) (hd : 0 < d) :
    IsBoundaryKernel (iteratedDeriv d S 0) (fun β α ↦
      (alpha k)⁻¹ * farWeight k d * sourcePair u Q G d (β-π,α)) := by
  obtain _|d := d
  · omega
  erw [operator_jet (G*Q) (exit k W Q) U S ho h₀ hf hs d,jet_factor]
  exact response_kernel hu hU hW (Q.comp ((G*Q)^d)) _

#print axioms continuous_bar
#print axioms continuous_backward
#print axioms source_integral
#print axioms source_continuous
#print axioms response_kernel
#print axioms jet_factor
#print axioms derivative_kernel

end Helmholtz.Instability.PatchChain
end
