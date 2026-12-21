import Helmholtz.OriginalContinuation
import Helmholtz.GrafTransfer

/-!
For Proposition 3.3 the first field is observed at the antipodal angle.
Lifting both its density and its direction through the *same* translation
on AddCircle leaves the synthesis unchanged. The right branch uses the
zero translation. The angular measure here is probability Haar measure.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology ComplexConjugate
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Acoustic
open Helmholtz.ScatteringPhysical Helmholtz.Continuation.GrafDensity

namespace Helmholtz.Continuation.Original

local instance twoPiAngle : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]

def onAngles (A : Angle → X) (t : ℝ) : X := A (t : Angle)

def standard (A : Angle → X) (g : Density) : X := ∫ t, g t • A t ∂σ

/-- C. Paper lines 484–512, 627–662, 699–702. Sufficient angular
integrability for the physical synthesis, with no pointwise bound on g. -/
theorem standard_integrable {A : Angle → X} (hA : MemLp A 2 σ) (g : Density) :
    Integrable (fun t => g t • A t) σ := by
  exact memLp_one_iff_integrable.mp (hA.smul (Lp.memLp g))

/-- C. Paper lines 484–512, 699–702. Lifting to arc length multiplies
the measure by 2π. A common change of angle preserves integrability. -/
theorem shifted_integrable {A : Angle → X} (hA : MemLp A 2 σ)
    (s : ℝ) (g : Density) :
    Integrable (fun t => pull g s t • onAngles A (t+s)) arc := by
  have hmk : MeasurePreserving (fun t : ℝ => (t : Angle)) arc volume := by
    simpa only [zero_add] using AddCircle.measurePreserving_mk (2 * π) 0
  have hr := measurePreserving_add_right (volume : Measure Angle) (s : Angle)
  have hvol : MemLp A 2 (volume : Measure Angle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact hA.smul_measure (by finiteness)
  have hshift : MemLp (fun t => onAngles A (t+s)) 2 arc :=
    hvol.comp_measurePreserving (hr.comp hmk)
  exact memLp_one_iff_integrable.mp (hshift.smul (pull_mass g s).1)

/-- C. Paper lines 500–512, 699–702. The angle shift is arbitrary.
The vector integral uses restriction of scalars to ℝ, the prefactor uses ℂ. -/
theorem shifted_eq_standard (A : Angle → X) (s : ℝ) (g : Density) :
    synthesise s (onAngles A) g = standard A g := by
  let f := fun t : Angle => g t • A t
  have h := AddCircle.integral_preimage (2 * π) 0
    (fun t : Angle => f (t + (s : Angle)))
  rw [zero_add, integral_add_right_eq_self f] at h
  have h' : (∫ t, pull g s t • onAngles A (t+s) ∂arc) = ∫ t, f t := h
  rw [synthesise, h', standard]
  erw [AddCircle.integral_haarAddCircle]
  rw [← Complex.ofReal_inv, show (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) =
    (2 * π : ℝ)⁻¹ • (1 : ℂ) by rw [Complex.real_smul, mul_one], smul_assoc, one_smul]
  <;> rfl

/-- C. Paper lines 699–702. The same density is passed unchanged to
the tilted and standard operators, for all k, including the endpoints. -/
theorem shifted_branch (A : ℝ → Angle → X) (s : ℝ) :
    (fun k => synthesise s (onAngles (A k))) = fun k => standard (A k) := by
  funext k g
  exact shifted_eq_standard _ _ _

/-- C. Paper lines 484–512, 702. Unshifted synthesis on both sides of
the pairing. The same prefactor works on the entire interval [k₀,∞). -/
theorem standard_pairing (P : X →L[ℂ] X →L[ℂ] ℂ)
    (A B : Angle → X) (D : Pattern) {k₀ k : ℝ} (h₀ : 0 < k₀) (hk : k₀ ≤ k)
    (hA : MemLp A 2 σ) (hB : MemLp B 2 σ)
    (hd : ∀ᵐ z ∂arcPair, D z = coeff k * P (onAngles A (z.1 + π)) (onAngles B z.2))
    (g h : Density) :
    ‖P (standard A g) (standard B h)‖ ≤ dataCost k₀ * ‖D‖ * ‖g‖ * ‖h‖ := by
  have he := pairing_estimate P (onAngles A) (onAngles B) D g h h₀ hk
    (shifted_integrable hA π g) (shifted_integrable hB 0 h) hd
  rw [shifted_eq_standard, shifted_eq_standard] at he
  exact he

/-- C. Paper lines 673–733. First choose a single threshold, cost and radius
from the lower cutoff and the common bounds of the two branches and the
dual estimate. Only then quantify the frequency, media and physical fields. -/
theorem uniform_standard_ball {α K₀ A B D T δ : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hk₀ : 0 < K₀)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (ht : 0 ≤ T) (hδ : 0 < δ) :
    ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (K : ℝ) (a b : Medium) (F : Forward)
        (ev : X → ℂ → ℂ) (P : X →L[ℂ] X →L[ℂ] ℂ)
        (L R : ℝ → Angle → X) (U V : ℂ → ℂ → X) (Y : ℝ),
        K₀ ≤ K → 0 ≤ Y → IntegrableOn (mismatch F a b) (Icc (α*K) K) →
        Branch U (fun k => standard (L k)) α K A B T δ →
        Branch V (fun k => standard (R k)) α K A B T δ →
        (∀ ξ, SameDisk (ev (U ξ 0)) (H₁ ξ)) →
        (∀ ξ, SameDisk (ev (V ξ 0)) (H₂ ξ)) →
        (∀ u v, P u v = ∫ x in Metric.ball (0 : ℂ) 1,
          diskContrast a b x * ev u x * ev v x) →
        (∀ u v, ‖P u v‖ ≤ D * Y * ‖u‖ * ‖v‖) →
        (∀ k ∈ Icc (α*K) K, MemLp (L k) 2 σ ∧ MemLp (R k) 2 σ) →
        (∀ k ∈ Icc (α*K) K, ∃ (v w : ℝ → Helmholtz.Data.Plane → ℂ) (G : Helmholtz.Data.Plane → Helmholtz.Data.Plane → ℂ),
          (∀ x y, G x y = G y x) ∧ VolumeSolution k a v G ∧ VolumeSolution k b w G ∧
          KernelFinite k a b v w G ∧ represents k v (F a k) ∧ represents k w (F b k) ∧
          (∀ t, SameDisk (ev (onAngles (L k) t)) (fun x => field k v t (chart.symm x))) ∧
          (∀ t, SameDisk (ev (onAngles (R k) t)) (fun x => field k w t (chart.symm x)))) →
        FourierBallBound (halfBall (mediumProfile a b)) K
          (bandMean (mismatch F a b) (α*K) K) Y C₀ C c := by
  let D' := max D (dataCost (α*K₀))
  have hd' : 0 ≤ D' := hd.trans (le_max_left _ _)
  have hcost := (profile_constants ha hb hd' ht hδ).1
  refine ⟨onset K₀ (profileRate T B),
    ballCost (profileCost A B D' δ) (dataRate (weightRate α) (δ/2) (profileRate T B)),
    1/16, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_left _ _),
    ballCost_pos hcost _, by norm_num, ?_⟩
  intro K a b F ev P L R U V Y hk hy hE left right hu hv reprP dual hm sols
  refine fourier_ball_from_volume a b F ev P (fun k => onAngles (L k))
    (fun k => onAngles (R k)) U V hα hα' hk₀ hk hy ha hb hd ht hδ hE
    ?_ ?_ hu hv reprP dual ?_ ?_ sols
  · rw [shifted_branch L π]
    exact left
  · rw [shifted_branch R 0]
    exact right
  · exact fun k h g => shifted_integrable (hm k h).1 π g
  · exact fun k h g => shifted_integrable (hm k h).2 0 g

#print axioms standard_integrable
#print axioms shifted_integrable
#print axioms shifted_eq_standard
#print axioms shifted_branch
#print axioms standard_pairing
#print axioms uniform_standard_ball

section PhysicalSynthesis

/-- C. Paper lines 484–486, 517–520. The plane waves in the complex
chart and in the physical forward problem have identical phase. -/
theorem plane_in_chart (k t : ℝ) (x : Helmholtz.Data.Plane) :
    plane k (chart x) (t : Angle) = Helmholtz.Acoustic.incident k t x := by
  rw [plane_polar, Helmholtz.Acoustic.incident, direction_inner, chart.norm_map]
  congr 1
  push_cast
  ring

variable (ν : Measure ℂ) [IsFiniteMeasure ν]

/-- C. Paper lines 517–520. A plane wave restricted to the observation disk. -/
theorem column_mem (k : ℝ) (t : Angle) :
    MemLp (fun x : ℂ => plane k x t) 2 ν := by
  have hc : Continuous (fun x : ℂ => plane k x t) := by unfold plane; fun_prop
  exact MemLp.of_bound hc.aestronglyMeasurable 1
    (Eventually.of_forall fun x => (plane_norm k x t).le)

def column (k : ℝ) (t : Angle) : Lp ℂ 2 ν := (column_mem ν k t).toLp _

/-- C. Paper lines 517–520. Strong continuity in the angular parameter
follows from the integral of the squared distance. No pointwise evaluation
of an arbitrary L² representative is treated as a continuous functional. -/
theorem column_continuous (k : ℝ) : Continuous (column ν k) := by
  rw [continuous_iff_continuousAt]
  intro t
  let d := fun s (x : ℂ) => ‖plane k x s - plane k x t‖ ^ 2
  have mass (s : Angle) : ‖column ν k s - column ν k t‖^2 = ∫ x, d s x ∂ν := by
    let f := column ν k s - column ν k t
    have hf : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂ν := by
      simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) f f
    refine hf.trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (column ν k s) (column ν k t),
      (column_mem ν k s).coeFn_toLp, (column_mem ν k t).coeFn_toLp] with x hx hs ht
    change ‖(column ν k s - column ν k t) x‖^2 = _
    rw [hx, Pi.sub_apply, column, column, hs, ht]
    <;> rfl
  have lim : Tendsto (fun s => ∫ x, d s x ∂ν) (𝓝 t) (𝓝 (0 : ℝ)) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝 t)
      (F := d) (f := d t) (fun _ => (2:ℝ)^2)
      (Eventually.of_forall fun s => (show Continuous (d s) by unfold d plane; fun_prop).aestronglyMeasurable)
      (Eventually.of_forall fun s => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ d s x from sq_nonneg _)]
        unfold d
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (plane k x s) (plane k x t)).trans
          (show ‖plane k x s‖ + ‖plane k x t‖ ≤ (2:ℝ) by rw [plane_norm, plane_norm]; norm_num)) 2)
      (integrable_const _) (Eventually.of_forall fun x =>
        (((plane_continuous k x).sub continuous_const).norm.pow 2).tendsto t)
    simpa only [show d t = fun _ => (0 : ℝ) by funext x; simp [d], integral_zero] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [lim.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with s hs
  rw [dist_eq_norm]
  have he : ‖column ν k s - column ν k t‖^2 < ε^2 := (mass s).trans_lt hs
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp he

/-- C. Paper lines 627–662. A continuous family of local fields has
finite angular energy on the normalized circle. -/
theorem angular_L2 (A : Angle → X) (hA : Continuous A) : MemLp A 2 σ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  exact MemLp.of_bound hA.aestronglyMeasurable C (Eventually.of_forall fun t => hC t (mem_univ t))

/-- C. Paper lines 627–662, 699. Identification of the X-valued synthesis
of free columns with the pointwise Herglotz integral used for Graf truncation.
Duality avoids attempting to evaluate an L² vector at a single point. -/
theorem standard_herglotz (k : ℝ) (g : Density) :
    standard (column ν k) g = herglotz ν k g := by
  have hw := standard_integrable (angular_L2 _ (column_continuous ν k)) g
  apply ext_inner_left ℂ
  intro q
  let u := fun (t : Angle) (x : ℂ) => conj (q x) * (plane k x t * g t)
  have hi : Integrable (Function.uncurry u) (σ.prod ν) := by
    have hplane : Continuous (fun z : Angle × ℂ => plane k z.2 z.1) := by
      unfold plane
      fun_prop
    have hm : AEStronglyMeasurable (Function.uncurry u) (σ.prod ν) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable q).comp_snd).mul
          (hplane.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g).comp_fst)
    refine (((Lp.memLp g).integrable (by norm_num)).norm.mul_prod
      ((Lp.memLp q).integrable (by norm_num)).norm).mono' hm ?_
    filter_upwards with z
    simp only [Function.uncurry, u, norm_mul, Complex.norm_conj, plane_norm, one_mul]
    exact (mul_comm _ _).le
  calc
    _ = ∫ t, inner ℂ q (g t • column ν k t) ∂σ :=
      ((innerSL ℂ q).integral_comp_comm hw).symm
    _ = ∫ t, ∫ x, u t x ∂ν ∂σ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul (g t) (column ν k t),
        (column_mem ν k t).coeFn_toLp] with x hx ht
      rw [RCLike.inner_apply', hx, Pi.smul_apply, smul_eq_mul, column, ht]
      unfold u
      ring
    _ = ∫ x, ∫ t, u t x ∂σ ∂ν := integral_integral_swap hi
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(incident_memLp ν k g).coeFn_toLp] with x hx
      change (∫ t, u t x ∂σ) = inner ℂ (q x) (((incident_memLp ν k g).toLp _) x)
      rw [RCLike.inner_apply', hx, GrafDensity.incident, ← integral_const_mul]
      <;> rfl

/-- C. Paper lines 484–486, 639–657. Pushing a bounded physical operator
through the Bochner integral gives the same density on both sides. -/
theorem standard_operator (k : ℝ) (Q : Lp ℂ 2 ν →L[ℂ] X) (g : Density) :
    standard (fun t => Q (column ν k t)) g = Q (herglotz ν k g) := by
  rw [← standard_herglotz, standard, standard,
    ← Q.integral_comp_comm (standard_integrable (angular_L2 _ (column_continuous ν k)) g)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul]

/-- C. Paper lines 638–657. The actual transfer formula of GrafTransfer,
bundled as a bounded map when the cutoff resolvent is supplied as a CLM. -/
def transferMap (k : ℝ) (R M N : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (L : (Lp ℂ 2 ν × Lp ℂ 2 ν) →L[ℂ] X) : Lp ℂ 2 ν →L[ℂ] X :=
  let C := ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) + ((k^2 : ℝ) : ℂ) • R.comp M
  L.comp (C.prod (((k^2 : ℝ) : ℂ) • N.comp C))

/-- C. Paper lines 638–657. Both the integrability and the 'total' synthesis
identity required by paper_graf_approximation follow from the factor on
individual incident waves. No separate synthesis estimate enters. -/
theorem transfer_columns (k : ℝ) (R M N : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (L : (Lp ℂ 2 ν × Lp ℂ 2 ν) →L[ℂ] X) :
    MemLp (fun t => transfer k R.toLinearMap M N L (column ν k t)) 2 σ ∧
    ∀ g : Density, standard (fun t => transfer k R.toLinearMap M N L (column ν k t)) g =
      transfer k R.toLinearMap M N L (herglotz ν k g) := by
  let Q := transferMap ν k R M N L
  exact ⟨angular_L2 (fun t => Q (column ν k t)) (Q.continuous.comp (column_continuous ν k)),
    standard_operator ν k Q⟩

#print axioms plane_in_chart
#print axioms column_mem
#print axioms column_continuous
#print axioms angular_L2
#print axioms standard_herglotz
#print axioms standard_operator
#print axioms transfer_columns
end PhysicalSynthesis
end Helmholtz.Continuation.Original
end
