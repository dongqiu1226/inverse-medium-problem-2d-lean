import Helmholtz.GrafSynthesis
import Helmholtz.GrafBudget

/- Application to Lemma 3.2. The same density is used in both estimates.
The operator L can be chosen by InteriorGraph.disk_lift for the small disks.
The physical resolvent identity and the identification of the Green kernel
are kept separate from the angular analysis. -/
noncomputable section
namespace Helmholtz.Continuation
open MeasureTheory Helmholtz2D.Radius GrafDensity

section Operators
variable {X Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedAddCommGroup W] [NormedSpace ℂ W]

def cutoffSource (P Q : W →L[ℂ] X) (u : W) := -((2 : ℂ) • P u) - Q u

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem source_estimate (P Q : W →L[ℂ] X) (u : W) {a : ℝ} (hu : ‖u‖ ≤ a) :
    ‖cutoffSource P Q u‖ ≤ (2*‖P‖+‖Q‖)*a := by
  refine GrafBudget.commutator (norm_nonneg P) (norm_nonneg Q)
    (P.le_opNorm u) (Q.le_opNorm u) ?_ hu
  exact (norm_sub_le _ _).trans (by rw [norm_neg, norm_smul, Complex.norm_ofNat])

def corrected (k : ℝ) (R : X →ₗ[ℂ] X) (M : X →L[ℂ] X) (v : X) :=
  v + ((k^2 : ℝ) : ℂ) • R (M v)

def transfer (k : ℝ) (R : X →ₗ[ℂ] X) (M N : X →L[ℂ] X) (L : (X × X) →L[ℂ] Z)
    (v : X) :=
  L (corrected k R M v, ((k^2 : ℝ) : ℂ) • N (corrected k R M v))

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem correction_bound (k : ℝ) (R : X →ₗ[ℂ] X) (M : X →L[ℂ] X)
    {C : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C) (hR : ∀ v, k * ‖R v‖ ≤ C * ‖v‖) (v : X) :
    ‖corrected k R M v‖ ≤ (1+C*‖M‖)*(1+k)*‖v‖ := by
  refine GrafBudget.scattering_factor hk hC (norm_nonneg M) (norm_nonneg v)
    (M.le_opNorm v) (hR (M v)) ?_
  unfold corrected
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_of_nonneg (sq_nonneg k)]

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem transfer_bound (k : ℝ) (R : X →ₗ[ℂ] X) (M N : X →L[ℂ] X)
    (L : (X × X) →L[ℂ] Z) {C : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hR : ∀ v, k * ‖R v‖ ≤ C * ‖v‖) (v w : X) :
    ‖transfer k R M N L v - transfer k R M N L w‖ ≤
      ‖L‖*(1+‖N‖)*(1+C*‖M‖)*(1+k)^3*‖v-w‖ := by
  have hc : corrected k R M v - corrected k R M w = corrected k R M (v-w) := by
    simp only [corrected, map_sub, smul_sub]
    abel
  let t := corrected k R M (v-w)
  have he : transfer k R M N L v - transfer k R M N L w =
      L (t, ((k^2 : ℝ) : ℂ) • N t) := by
    rw [transfer, transfer, ← map_sub]
    congr 1
    apply Prod.ext
    · exact hc
    · change ((k^2 : ℝ) : ℂ) • N (corrected k R M v) -
        ((k^2 : ℝ) : ℂ) • N (corrected k R M w) = _
      rw [← smul_sub, ← map_sub, hc]
  rw [he]
  refine GrafBudget.homogeneous_lift hk (norm_nonneg N) (norm_nonneg L) (norm_nonneg t)
    (correction_bound k R M hk hC hR (v-w)) (N.le_opNorm t) ?_
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  change max ‖t‖ ‖((k^2 : ℝ) : ℂ) • N t‖ ≤ _
  rw [norm_smul, Complex.norm_of_nonneg (sq_nonneg k)]
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (norm_nonneg _))

#print axioms source_estimate
#print axioms correction_bound
#print axioms transfer_bound
end Operators

variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Lemma 3.2 with the physical input isolated. The constants use only
the cutoff norms, volume factors, medium norms and uniform estimates. -/
-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem paper_graf_approximation {W Z B : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup B]
    (P Q : W →L[ℂ] Lp ℂ 2 μ) (u : W) (h : B) (v : Lp ℂ 2 ν)
    (R : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) (M N : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (L : (Lp ℂ 2 ν × Lp ℂ 2 ν) →L[ℂ] Z) (U : Z) (V : Density → Z)
    {H : ℝ → ℕ → ℂ} {α K k C A Cᵣ : ℝ}
    (ha : 0 < α) (hK : 0 < K) (hk : α*K ≤ k) (hkK : k ≤ K)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hCr : 0 ≤ Cᵣ)
    (hH : HankelData H k C) (hg : PolarGraf H k)
    (annulus : ∀ᵐ y ∂μ, 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5) (disk : ∀ᵐ x ∂ν, ‖x‖ ≤ 9/8)
    (meas : ∀ j, AEStronglyMeasurable (fun y : ℂ => H (k*‖y‖) j) μ)
    (hu : ‖u‖ ≤ A*(1+k)^3*‖h‖)
    (free : ∀ᵐ x ∂ν, v x = ∫ y, (outgoingFactor * H (k*‖x-y‖) 0) * cutoffSource P Q u y ∂μ)
    (hR : ∀ w, k * ‖R w‖ ≤ Cᵣ * ‖w‖)
    (factor : U = transfer k R M N L v)
    (total : ∀ g, V g = transfer k R M N L (herglotz ν k g)) :
    let P₀ := max (2*C*Real.sqrt (μ.real Set.univ))
      (2*Real.sqrt (μ.real Set.univ)*Real.sqrt (ν.real Set.univ))
    let D := grafConstant α ((2*‖P‖+‖Q‖)*A) P₀ C (‖L‖*(1+‖N‖)*(1+Cᵣ*‖M‖))
    0 < D ∧ 0 < grafDecay ∧ ∀ m : ℕ, 1 ≤ (m : ℝ) → 16*K ≤ (m : ℝ) →
      ∃ g : Density, ‖g‖ ≤ D * Real.exp (D * price K m) * ‖h‖ ∧
        ‖U - V g‖ ≤ D * Real.exp (-(grafDecay * m)) * ‖h‖ := by
  have hk' := (mul_pos ha hK).trans_le hk
  let m := fourierModes (cutoffSource P Q u) v hH hk' hC hg annulus disk meas free
  refine graf_approximation (cutoffSource P Q u) h v U (transfer k R M N L)
    (herglotz ν k) V (A := (2*‖P‖+‖Q‖)*A)
    (P := max (2*C*Real.sqrt (μ.real Set.univ))
      (2*Real.sqrt (μ.real Set.univ)*Real.sqrt (ν.real Set.univ)))
    (L := ‖L‖*(1+‖N‖)*(1+Cᵣ*‖M‖))
    ha hK hk hkK (by positivity) (by positivity) hC (by positivity) hH ?_ factor total
    (fun g => transfer_bound k R M N L hk'.le hCr hR v (herglotz ν k g)) ?_
  · refine (source_estimate P Q u hu).trans ?_
    exact le_of_eq (by ring)
  · intro n _ _
    exact m.truncation (by norm_num) hC (le_max_left _ _) (le_max_right _ _) hH ha hK hk n

#print axioms paper_graf_approximation
end Helmholtz.Continuation
end
