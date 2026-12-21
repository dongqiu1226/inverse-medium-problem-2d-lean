import InxRapid
import CircularComparison

/-!
Paper 1449–1472. Angular tails must contain ‖n₁−n₂‖₂, even when the two
media coincide. An L² spatial multiplier has operator norm controlled by
its essential supremum, which can be much larger than its L² norm. Use
the graph of u ↦ (n₁−n₂)u / ‖n₁−n₂‖₂. The only uniform graph bounds
needed are on bounded individual source columns. For each fixed pair
the graph map is continuous, with no uniform operator estimate.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

variable {ν : Measure Plane} [IsFiniteMeasure ν]

abbrev Pair (ν : Measure Plane) := Field ν × Field ν
abbrev EndField (ν : Measure Plane) := Field ν →L[ℂ] Field ν

def Multiplies (v : Field ν) (M : EndField ν) : Prop :=
  ∀ u : Field ν, ∀ᵐ z ∂ν, M u z = v z * u z

def lift (v : Field ν) (M : EndField ν) : Field ν →L[ℂ] Pair ν :=
  (ContinuousLinearMap.id ℂ (Field ν)).prod (((‖v‖:ℂ))⁻¹ • M)

theorem lift_fst (v : Field ν) (M : EndField ν) (u : Field ν) :
    (lift v M u).1 = u := rfl

theorem lift_snd (v : Field ν) (M : EndField ν) (u : Field ν) :
    (lift v M u).2 = ((‖v‖:ℂ))⁻¹ • M u := rfl

theorem mult_zero {v : Field ν} {M : EndField ν} (h : Multiplies v M)
    (hz : ‖v‖ = 0) (u : Field ν) : M u = 0 := by
  have hv := norm_eq_zero.mp hz
  subst v
  apply Lp.ext
  have hzero : ∀ᵐ z ∂ν, (0 : Field ν) z = 0 := Lp.coeFn_zero ℂ 2 ν
  filter_upwards [h u,hzero] with z he h₀
  simp only [he,h₀,zero_mul]

theorem restore {v : Field ν} {M : EndField ν} (h : Multiplies v M) (u : Field ν) :
    (‖v‖:ℂ) • (lift v M u).2 = M u := by
  by_cases hz : ‖v‖ = 0
  · rw [hz,Complex.ofReal_zero,zero_smul,mult_zero h hz]
  · rw [lift_snd,smul_inv_smul₀ (by exact_mod_cast hz : (‖v‖:ℂ) ≠ 0)]

theorem mult_bounded {v : Field ν} {M : EndField ν} (h : Multiplies v M)
    {u : Field ν} {b : ℝ} (hb : 0 ≤ b) (hu : ∀ᵐ z ∂ν, ‖u z‖ ≤ b) :
    ‖M u‖ ≤ b * ‖v‖ := by
  have he : ‖M u‖ ≤ ‖(b:ℂ) • v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu,h u,Lp.coeFn_smul (b:ℂ) v] with z hz hm hs
    rw [hm,hs,Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg hb,mul_comm]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hb] at he
  exact he

def probeCost (ν : Measure Plane) := Real.sqrt (area ν)+1

theorem probe_pos (ν : Measure Plane) : 0 < probeCost ν := by
  unfold probeCost
  positivity

theorem lift_bound {v : Field ν} {M : EndField ν} (h : Multiplies v M)
    {u : Field ν} {b : ℝ} (hb : 0 ≤ b) (hu : ∀ᵐ z ∂ν, ‖u z‖ ≤ b) :
    ‖lift v M u‖ ≤ probeCost ν * b := by
  have ha : 0 ≤ area ν := ENNReal.toReal_nonneg
  rw [Prod.norm_def,lift_fst,lift_snd,probeCost,add_mul,one_mul]
  refine max_le ?_ ?_
  · have hi : ∀ᵐ z ∂ν, ‖u z‖^2 ≤ b^2 :=
      hu.mono fun z hz => pow_le_pow_left₀ (norm_nonneg _) hz _
    have he := Real.sqrt_le_sqrt (norm_sq_bound hi)
    rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul ha,Real.sqrt_sq hb] at he
    exact he.trans (le_add_of_nonneg_right hb)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hz : ‖v‖ = 0
    · rw [hz,inv_zero,zero_mul]
      exact hb
    · rw [inv_mul_eq_div,div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))]
      exact mult_bounded h hb hu

theorem map_expansion {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (T : E →L[ℂ] F) {f : ℝ → E} {a : ℤ → E} (h : Expansion f a) :
    Expansion (T ∘ f) (T ∘ a) := by
  refine ⟨T.continuous.comp h.1,?_,?_⟩
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => T.le_opNorm (a i))
      (h.2.1.mul_left ‖T‖)
  · intro t
    have hx : Tendsto (fun I : Finset ℤ => T (∑ i ∈ I, sectionMode a i t))
        atTop (𝓝 (T (f t))) := (T.continuous.tendsto (f t)).comp (h.2.2 t)
    simpa only [HasSum,Function.comp_def,sectionMode,map_sum,map_smul] using! hx

theorem map_point {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F)
    (H : ℤ → ℂ) (V : ℤ → E) :
    T ∘ pointMode H V = pointMode H (T ∘ V) := by
  funext i
  simp only [Function.comp_apply,pointMode,map_smul]

theorem map_plane {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F)
    (c : ℂ) (V : ℤ → E) :
    T ∘ planeMode c V = planeMode c (T ∘ V) := by
  funext i
  simp only [Function.comp_apply,planeMode,map_smul]

theorem point_lifted_bound {v : Field ν} {M : EndField ν} (hv : Multiplies v M)
    {H : Profile} (h : Nicholson H) {q k R : ℝ} (hq : 0 ≤ q) (h₁ : q < 1)
    (hk : 0 < k) (hR : 0 < R) (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (i : ℤ) :
    ‖pointMode (signedFactor H (k*R)) (lift v M ∘ columns ν hk.le) i‖ ≤
      probeCost ν * sourceEnvelope q (k*R) i := by
  rw [← map_point,Function.comp_apply]
  refine lift_bound hv (source_nonneg q (k*R) i) ?_
  filter_upwards [source_ae ν h hq h₁ hk hR hz i,
    Lp.coeFn_smul (Complex.I/4 * signedFactor H (k*R) i) (columns ν hk.le i)] with z he hs
  rw [pointMode,hs,Pi.smul_apply,norm_smul,norm_mul,norm_div,Complex.norm_I,
    show ‖(4:ℂ)‖ = 4 by norm_num,one_div,inv_mul_eq_div]
  exact he

theorem abs_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a : ℤ → E}
    (ha : Summable (fun i => ‖a i‖)) :
    quadraticSum a ≤ absSum a ^ 2 := by
  have hb : ∀ i, ‖a i‖^2 ≤ ‖a i‖ * (∑' j, ‖a j‖) :=
    fun i => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (ha.le_tsum _ (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  have hs := ha.mul_right (∑' j, ‖a j‖)
  have ht := Summable.of_nonneg_of_le (fun i => sq_nonneg _) hb hs
  exact (ht.tsum_le_tsum hb hs).trans_eq (by rw [tsum_mul_right,absSum,sq])

/-- The only use of the graph's operator norm is the existence of
the expansion for a fixed pair. The tail cost below uses the spatial
L² norm of the contrast through lift_bound. -/
theorem lifted_expansions {v : Field ν} {M : EndField ν}
    {H : Profile} (d : Relations H) (h : Nicholson H) {q k R : ℝ}
    (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (hg : InteriorGraf H k R) :
    Expansion (lift v M ∘ source d h h₁ hk hR hz)
      (pointMode (signedFactor H (k*R)) (lift v M ∘ columns ν hk.le)) ∧
    Expansion (lift v M ∘ outgoing ν k)
      (planeMode (-Complex.I) (lift v M ∘ columns ν hk.le)) ∧
    Expansion (lift v M ∘ incoming ν k)
      (planeMode Complex.I (lift v M ∘ columns ν hk.le)) := by
  obtain ⟨ho,hi⟩ := expansion_both ν hk.le hz
  rw [← map_point,← map_plane,← map_plane]
  exact ⟨map_expansion _ (expanded_source d h hq h₁ hk hR hz hg),
    map_expansion _ ho,map_expansion _ hi⟩

theorem lifted_cost {v : Field ν} {M : EndField ν} (hv : Multiplies v M)
    {H : Profile} (h : Nicholson H) {q k R : ℝ}
    (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) :
    absSum (pointMode (signedFactor H (k*R)) (lift v M ∘ columns ν hk.le)) ≤
      probeCost ν * majorSum (columnSize q (k*R)) (geometric q) (index q (k*R)) := by
  obtain ⟨hs,he⟩ := source_summable hq h₁ (k*R)
  have hm := point_lifted_bound hv h hq h₁ hk hR hz
  have ha := hs.mul_left (probeCost ν)
  have hb := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hm ha
  refine (hb.tsum_le_tsum hm ha).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left he (probe_pos ν).le

#print axioms lift_fst
#print axioms lift_snd
#print axioms mult_zero
#print axioms restore
#print axioms mult_bounded
#print axioms probe_pos
#print axioms lift_bound
#print axioms map_expansion
#print axioms map_point
#print axioms map_plane
#print axioms point_lifted_bound
#print axioms abs_quadratic
#print axioms lifted_expansions
#print axioms lifted_cost

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
