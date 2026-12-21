import ScDiracWeight

/-!
Lemma 4.2, lines 893–896. Realize mollified Dirac rows in the
complex L² space. The test symbol is any continuous function
of growth |2πξ|^k. In particular it includes the spatial
derivative factors and the point evaluation symbol 1.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


abbrev physical : Coordinates (volume : Measure Plane) := physicalFrame.toLinearIsometry

def sourceSymbol (h : ℝ) (m : ℕ) (b : Plane → ℂ) (x ξ : Plane) : ℂ :=
  (bessel h m ξ : ℂ) * conj (posPhase x ξ * b ξ)

def sourceCost (D : ℝ) := 8 * D * Real.sqrt diskArea

variable {b : Plane → ℂ} {h D : ℝ} {k m : ℕ}

theorem source_bound (hh : 0 < h) (hd : 0 ≤ D)
    (hb : ∀ ξ, ‖b ξ‖ ≤ D*‖scaled 1 ξ‖^k) (hk : k ≤ m) (x ξ : Plane) :
    ‖sourceSymbol h m b x ξ‖^2 ≤ (D*(h⁻¹)^k)^2 * (4*phaseMajorant h ξ) := by
  have he : ‖sourceSymbol h m b x ξ‖ ≤ D*(h⁻¹)^k*bessel h 0 ξ := by
    rw [sourceSymbol,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (bessel_pos _ _ _),Complex.norm_conj,norm_mul,show ‖posPhase x ξ‖ = 1 by simp [posPhase,Complex.norm_exp],one_mul,
      mul_comm]
    refine (mul_le_mul_of_nonneg_right (hb ξ) (bessel_pos _ _ _).le).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (derivative_weight hh hk ξ) hd
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  rw [mul_pow (D*(h⁻¹)^k)]
  exact mul_le_mul_of_nonneg_left (bessel_dominant _ _) (sq_nonneg _)

theorem signal_sq_mass (u : Signal) :
    ‖u‖^2 = ∫ ξ, ‖physical u ξ‖^2 := by
  have he : (inner ℂ (physical u) (physical u)).re = ∫ ξ, ‖physical u ξ‖^2 := by
    have hi := L2.integrable_inner (𝕜 := ℂ) (physical u) (physical u)
    rw [L2.inner_def]
    change Complex.reCLM (∫ ξ, inner ℂ (physical u ξ) (physical u ξ)) = _
    rw [← Complex.reCLM.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards with ξ
    change (inner ℂ (physical u ξ) (physical u ξ)).re = _
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (physical u ξ)
  rw [← he]
  conv_lhs => rw [← physical.norm_map u]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (physical u)).symm

theorem source_exists (hh : 0 < h) (hd : 0 ≤ D) (hc : Continuous b)
    (hb : ∀ ξ, ‖b ξ‖ ≤ D*‖scaled 1 ξ‖^k) (hk : k ≤ m) (x : Plane) :
    ∃ u : Signal, ((fun ξ ↦ physical u ξ) =ᵐ[volume] sourceSymbol h m b x) ∧
      ‖u‖ ≤ sourceCost D * (h⁻¹)^(k+1) := by
  let f := sourceSymbol h m b x
  let a := (D*(h⁻¹)^k)^2
  have hcont : Continuous f := by
    have hbcont := bessel_continuous h m
    unfold f sourceSymbol posPhase
    fun_prop
  have hi : Integrable (fun ξ ↦ ‖f ξ‖^2) := by
    refine (((majorant_mass hh).1.const_mul 4).const_mul a).mono_nonneg
      (hcont.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall (source_bound hh hd hb hk x))
  have hl := (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hi
  obtain ⟨u,hu⟩ := physicalFrame.surjective (hl.toLp f)
  have he : (fun ξ ↦ physical u ξ) =ᵐ[volume] f := by
    change (fun ξ ↦ physicalFrame u ξ) =ᵐ[volume] f
    rw [hu]
    exact hl.coeFn_toLp
  refine ⟨u,he,?_⟩
  have hm : ‖u‖^2 ≤ (sourceCost D * (h⁻¹)^(k+1))^2 := by
    rw [signal_sq_mass]
    have hq : (fun ξ ↦ ‖physical u ξ‖^2) =ᵐ[volume] fun ξ ↦ ‖f ξ‖^2 :=
      he.mono (fun _ h ↦ congrArg (fun z : ℂ => ‖z‖^2) h)
    rw [integral_congr_ae hq]
    refine (integral_mono hi (((majorant_mass hh).1.const_mul 4).const_mul a)
      (source_bound hh hd hb hk x)).trans_eq ?_
    rw [integral_const_mul,integral_const_mul,(majorant_mass hh).2,sourceCost]
    have ha : 0 ≤ diskArea := ENNReal.toReal_nonneg
    unfold a
    rw [mul_pow (8 * D * Real.sqrt diskArea),
      mul_pow (8*D),Real.sq_sqrt ha,pow_succ (h⁻¹) k]
    ring
  have hp : 0 ≤ sourceCost D * (h⁻¹)^(k+1) := by unfold sourceCost; positivity
  nlinarith


theorem point_sources (hh : 0 < h) (m : ℕ) :
    ∃ q : Plane → Signal, ∀ x,
      ((fun ξ ↦ physical (q x) ξ) =ᵐ[volume] sourceSymbol h m (fun _ ↦ 1) x) ∧
      ‖q x‖ ≤ sourceCost 1 * h⁻¹ := by
  choose q hq using fun x ↦ source_exists hh zero_le_one
    (b := fun _ ↦ 1) continuous_const (k := 0) (fun _ ↦ by simp) (Nat.zero_le m) x
  exact ⟨q,fun x ↦ ⟨(hq x).1,by simpa using (hq x).2⟩⟩

theorem bessel_operator (h : ℝ) (m : ℕ) :
    ∃ J : Op, ‖J‖ ≤ 1 ∧ Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J := by
  have hc : Continuous (fun ξ ↦ (bessel h m ξ : ℂ)) := by
    exact Complex.continuous_ofReal.comp (bessel_continuous h m)
  exact spectral_multiplier physical physicalFrame.surjective hc.measurable
    zero_le_one (fun ξ ↦ by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bessel_pos _ _ _)]
      exact bessel_one _ _ _)

theorem point_evaluation {J : Op}
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J)
    {q : Plane → Signal}
    (hq : ∀ x, (fun ξ ↦ physical (q x) ξ) =ᵐ[volume] sourceSymbol h m (fun _ ↦ 1) x)
    (f : Signal) (x : Plane) :
    inner ℂ (q x) f = inverseIntegral (fun ξ ↦ physical (J f) ξ) x := by
  rw [← physical.inner_map_map (q x) f,L2.inner_def,inverseIntegral]
  apply integral_congr_ae
  filter_upwards [hj f,hq x] with ξ he hx
  change physical f ξ * conj (physical (q x) ξ) = _
  rw [he,hx,sourceSymbol,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,mul_one]
  ring

#print axioms source_bound
#print axioms signal_sq_mass
#print axioms source_exists
#print axioms point_sources
#print axioms bessel_operator
#print axioms point_evaluation

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
