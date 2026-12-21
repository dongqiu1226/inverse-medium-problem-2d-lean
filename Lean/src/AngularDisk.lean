import FiniteAngular
import AngularGradient

/-!
# The angular example on the physical Euclidean disk

Class C, Lemma 5.8. Use the same mode, rotated coordinates and medium
as Helmholtz.Concentration.Angular. All fields use the restriction of
Lebesgue measure to the support disk of radius 1/4. The only remaining
free operator input of the final theorem is its radial integral
representation and the local norm estimate.
-/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Classical
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Concentration

def domain : Set Plane := Metric.closedBall (0 : Plane) (1/4)
def μ : Measure Plane := volume.restrict domain

theorem mem_domain {z : Plane} : z ∈ domain ↔ ‖z‖ ≤ 1/4 := by
  simp [domain,Metric.mem_closedBall,dist_zero_right]

theorem domain_measurable : MeasurableSet domain := measurableSet_closedBall

instance finite : IsFiniteMeasure μ where
  measure_univ_lt_top := by
    rw [μ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (isCompact_closedBall _ _).measure_lt_top

theorem domain_ae : ∀ᵐ z ∂μ, z ∈ domain := ae_restrict_mem domain_measurable

theorem positive_area : 0 < area μ := by
  have hp : 0 < volume (Metric.ball (0:Plane) (1/4)) :=
    Metric.isOpen_ball.measure_pos volume ⟨_,Metric.mem_ball_self (by norm_num)⟩
  have hv : 0 < volume domain := hp.trans_le (measure_mono Metric.ball_subset_closedBall)
  rw [area,μ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact ENNReal.toReal_pos hv.ne' (isCompact_closedBall _ _).measure_lt_top.ne

/-- The extension by zero only affects a null set for μ. The conjugate
matches x₁ cos θ + x₂ sin θ in the real phase. -/
def point (z : Plane) := if z ∈ domain then conj (Angular.coord z) else 0

theorem point_measurable : Measurable point := by
  have hc : Continuous Angular.coord := by
    have he : Angular.coord = fun z : Plane => (z 0 : ℂ) + (z 1 : ℂ) * Complex.I := by
      funext z
      apply Complex.ext <;> simp [Angular.coord]
    rw [he]
    fun_prop
  exact Measurable.ite domain_measurable (by fun_prop) measurable_const

theorem radius (z : Plane) : ‖point z‖ ≤ 1/4 := by
  by_cases hz : z ∈ domain
  · rw [point,if_pos hz,Complex.norm_conj,Angular.coord_norm]
    exact mem_domain.mp hz
  · rw [point,if_neg hz,norm_zero]
    norm_num

theorem phase_agrees (θ : ℝ) :
    ∀ᵐ z ∂μ, ray (point z) θ = z 0*Real.cos θ + z 1*Real.sin θ := by
  filter_upwards [domain_ae] with z hz
  rw [ray_eq,point,if_pos hz]
  simp [Angular.coord]
  <;> ring

theorem distance_agrees {x y : Plane} (hx : x ∈ domain) (hy : y ∈ domain) :
    ‖point x - point y‖ = ‖x-y‖ := by
  have he : Angular.coord x - Angular.coord y = Angular.coord (x-y) := by
    apply Complex.ext <;> simp [Angular.coord]
  rw [point,point,if_pos hx,if_pos hy,← map_sub,Complex.norm_conj,he,Angular.coord_norm]

def spin (N : ℕ) := Angular.rot (turn (Real.pi/N))

theorem spin_preserves (N : ℕ) : MeasurePreserving (spin N) μ μ := by
  have h : MeasurePreserving (spin N) volume volume := Angular.rot_measure (turn_unit _)
  have he : spin N ⁻¹' domain = domain := by
    ext z
    rw [mem_preimage,mem_domain,mem_domain,spin,Angular.rot_norm (turn_unit _)]
  refine ⟨h.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply h.measurable hs,μ,
    Measure.restrict_apply (hs.preimage h.measurable),Measure.restrict_apply hs]
  have he' : spin N ⁻¹' s ∩ domain = spin N ⁻¹' (s ∩ domain) := by
    rw [preimage_inter,he]
  rw [he',← Measure.map_apply h.measurable (hs.inter domain_measurable),h.map_eq]

theorem spin_point (N : ℕ) (x : Plane) :
    point (spin N x) = point x * turn (-(Real.pi/N)) := by
  have hs : spin N x ∈ domain ↔ x ∈ domain := by
    rw [mem_domain,mem_domain,spin,Angular.rot_norm (turn_unit _)]
  have hc : conj (turn (Real.pi/N)) = turn (-(Real.pi/N)) := by simp [turn_formula, -Complex.ofReal_sin, -Complex.ofReal_cos]
  by_cases hx : x ∈ domain
  · rw [point,point,if_pos (hs.mpr hx),if_pos hx,spin,Angular.coord_rot,map_mul,hc,mul_comm]
  · rw [point,point,if_neg (mt hs.mp hx),if_neg hx,zero_mul]

def radialFactor (a r : ℝ) := a * Angular.cutoff r

theorem factor_bound (a r : ℝ) : |radialFactor a r| ≤ |a| := by
  rw [radialFactor,abs_mul,abs_of_nonneg Angular.cutoff.nonneg]
  exact mul_le_of_le_one_right (abs_nonneg _) Angular.cutoff.le_one

theorem mode_agrees (N : ℕ) (a : ℝ) {z : Plane} (hz : z ∈ domain) :
    mode N (radialFactor a) (point z) = a * Angular.mode N z := by
  have he : point z / (‖point z‖:ℂ) = conj (Angular.unitCoord z) := by
    rw [point,if_pos hz,Complex.norm_conj,Angular.coord_norm,Angular.unitCoord,map_div₀,
      Complex.conj_ofReal]
  rw [mode,he,← map_pow,Complex.conj_re,point,if_pos hz,Complex.norm_conj,
    Angular.coord_norm]
  simp [radialFactor,Angular.mode,Angular.pureMode,Angular.radial,Complex.mul_re]
  <;> ring

def signedMedium (N : ℕ) (a : ℝ) (s : Bool) (z : Plane) :=
  Angular.medium N (if s then -a else a) z

def multiplier (N : ℕ) (a : ℝ) (s : Bool) (z : Plane) : ℂ :=
  ((signedMedium N a s z - 1 : ℝ) : ℂ)

theorem zero_off_disk (N : ℕ) (a : ℝ) (s : Bool) {z : Plane} (hz : z ∉ domain) :
    signedMedium N a s z = 1 := by
  have hr := (lt_of_not_ge (mt mem_domain.mpr hz)).le
  simp [signedMedium,Angular.medium,Angular.mode_zero N (Or.inr hr)]

theorem multiplier_agrees (N : ℕ) (a : ℝ) (s : Bool) {z : Plane} (hz : z ∈ domain) :
    multiplier N a s z = signedValue (fun x => mode N (radialFactor a) (point x)) s z := by
  cases s <;>
    simp [multiplier,signedMedium,Angular.medium,signedValue,mode_agrees N a hz]
  <;> ring

theorem multiplier_norm (N : ℕ) (a : ℝ) (s : Bool) (x : Plane) :
    ‖multiplier N a s x‖ ≤ |a| := by
  have h := mul_le_of_le_one_right (abs_nonneg a) (Angular.mode_bound N x)
  cases s <;> simpa [multiplier,signedMedium,Angular.medium,Complex.norm_real,
    Real.norm_eq_abs,abs_mul] using h

theorem multiplier_measurable (N : ℕ) (a : ℝ) (s : Bool) : Measurable (multiplier N a s) := by
  have hc := (Angular.mode_smooth N).continuous
  unfold multiplier signedMedium Angular.medium
  fun_prop

/-- Obtain a bounded operator directly from the rotated L² classes. -/
theorem rotation_operator (N : ℕ) :
    ∃ U : Operator (Field μ), ∀ v, ∀ᵐ x ∂μ, U v x = v (spin N x) := by
  have hR := spin_preserves N
  have hm (v : Field μ) : MemLp (fun x => v (spin N x)) 2 μ :=
    (Lp.memLp v).comp_measurePreserving hR
  let P (v : Field μ) : Field μ := (hm v).toLp _
  have hp (v : Field μ) : ∀ᵐ x ∂μ, P v x = v (spin N x) := (hm v).coeFn_toLp
  have hnorm (v : Field μ) : ‖P v‖ = ‖v‖ := by
    have hh : inner ℂ (P v) (P v) = inner ℂ v v := by
      rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
      have hi : AEStronglyMeasurable (fun x => inner ℂ (v x) (v x)) (Measure.map (spin N) μ) := by
        rw [hR.map_eq]
        exact (Lp.aestronglyMeasurable v).inner (Lp.aestronglyMeasurable v)
      have he := integral_map hR.measurable.aemeasurable hi
      rw [hR.map_eq] at he
      rw [he]
      apply integral_congr_ae
      filter_upwards [hp v] with x hx
      rw [hx]
    have hs : ‖P v‖^2 = ‖v‖^2 := by
      simpa [inner_self_eq_norm_sq_to_K] using congrArg norm hh
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hs
  let L : Field μ →ₗ[ℂ] Field μ := {
    toFun := P
    map_add' := by
      intro v w
      apply Lp.ext
      filter_upwards [hp (v+w),hR.quasiMeasurePreserving.ae (Lp.coeFn_add v w),
        hp v,hp w,Lp.coeFn_add (P v) (P w)] with x hx ht hv hw hs
      change (v+w) (spin N x) = v (spin N x) + w (spin N x) at ht
      rw [hx,ht,hs,Pi.add_apply,hv,hw]
    map_smul' := by
      intro c v
      apply Lp.ext
      filter_upwards [hp (c • v),hR.quasiMeasurePreserving.ae (Lp.coeFn_smul c v),
        hp v,Lp.coeFn_smul c (P v)] with x hx ht hv hs
      change (c • v) (spin N x) = c * v (spin N x) at ht
      change P (c • v) x = (c • P v) x
      simp only [hx,ht,hs,Pi.smul_apply,hv,smul_eq_mul] }
  have hb (v : Field μ) : ‖L v‖ ≤ 1 * ‖v‖ := by rw [one_mul]; exact (hnorm v).le
  exact ⟨L.mkContinuous 1 hb,hp⟩

theorem multiplication_operator (N : ℕ) (a : ℝ) (s : Bool) :
    ∃ M : Operator (Field μ), ∀ v, ∀ᵐ x ∂μ, M v x = multiplier N a s x * v x := by
  let q := multiplier N a s
  have hq := multiplier_measurable N a s
  have hpoint (v : Field μ) (x : Plane) :
      ‖q x * v x‖ ≤ ‖(a:ℂ) * v x‖ := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (multiplier_norm N a s x) (norm_nonneg _)
  have hm (v : Field μ) : MemLp (fun x => q x * v x) 2 μ := by
    have hu := Lp.memLp ((a:ℂ) • v)
    refine hu.mono (hq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) ?_
    filter_upwards [Lp.coeFn_smul (a:ℂ) v] with x hx
    rw [hx]
    exact hpoint v x
  let P (v : Field μ) : Field μ := (hm v).toLp _
  have hp (v : Field μ) : ∀ᵐ x ∂μ, P v x = q x * v x := (hm v).coeFn_toLp
  let L : Field μ →ₗ[ℂ] Field μ := {
    toFun := P
    map_add' := by
      intro v w
      apply Lp.ext
      filter_upwards [hp (v+w),Lp.coeFn_add v w,hp v,hp w,Lp.coeFn_add (P v) (P w)]
        with x hx ht hv hw hs
      simp only [hx,ht,hs,Pi.add_apply,hv,hw,mul_add]
    map_smul' := by
      intro c v
      apply Lp.ext
      filter_upwards [hp (c • v),Lp.coeFn_smul c v,hp v,Lp.coeFn_smul c (P v)]
        with x hx ht hv hs
      change P (c • v) x = (c • P v) x
      simp only [hx,ht,hs,Pi.smul_apply,hv,smul_eq_mul]
      <;> ring }
  have hb (v : Field μ) : ‖L v‖ ≤ |a| * ‖v‖ := by
    have hv : ‖P v‖ ≤ ‖(a:ℂ) • v‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hp v,Lp.coeFn_smul (a:ℂ) v] with x hx hs
      rw [hx,hs]
      exact hpoint v x
    simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs] using! hv
  exact ⟨L.mkContinuous |a| hb,hp⟩

/-- The angular response is the volume-source integral for the physical
signed medium. The conjugation is on the observation plane wave. -/
def physicalKernel (k : ℝ) (N : ℕ) (a : ℝ) (u : Bool → ℝ → Field μ)
    (s : Bool) (β α : ℝ) :=
  farConstant k * ∫ x : Plane, turn (-(k * (x 0 * Real.cos β + x 1 * Real.sin β))) *
    (multiplier N a s x * u s α x) ∂μ

theorem kernel_eq (k : ℝ) (N : ℕ) (a : ℝ) (u : Bool → ℝ → Field μ)
    {M : Bool → Operator (Field μ)}
    (hM : ∀ s v, ∀ᵐ x ∂μ, M s v x = multiplier N a s x * v x)
    (s : Bool) :
    angularKernel (farConstant k) (planeWave (μ := μ) point_measurable k) M u s =
      physicalKernel k N a u s := by
  funext β α
  rw [angularKernel,physicalKernel,MeasureTheory.L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [planeWave_value (μ := μ) point_measurable k β,
    phase_agrees β,hM s (u s α)] with x hx he hm
  rw [hx,he,hm]
  have hc (t : ℝ) : conj (turn t) = turn (-t) := by simp [turn_formula, -Complex.ofReal_sin, -Complex.ofReal_cos]
  rw [RCLike.inner_apply]
  simp only [hc]
  <;> ring

def outgoingEquation (k : ℝ) (K : ℝ → ℂ) (N : ℕ) (a : ℝ) (u : Bool → ℝ → Field μ) :
    Prop :=
  ∀ s θ, ∀ᵐ x : Plane ∂μ, u s θ x =
    turn (k * (x 0 * Real.cos θ + x 1 * Real.sin θ)) +
      ∫ y : Plane, K ‖x-y‖ * (multiplier N a s y * u s θ y) ∂μ

theorem original_equation {k a : ℝ} {N : ℕ}
    {G : Operator (Field μ)} {K : ℝ → ℂ}
    (hrep : ∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, K ‖x-y‖ * v y ∂μ)
    {M : Bool → Operator (Field μ)}
    (hM : ∀ s v, ∀ᵐ x ∂μ, M s v x = multiplier N a s x * v x)
    {u : Bool → ℝ → Field μ}
    (he : ∀ s θ, u s θ = planeWave point_measurable k θ + G (M s (u s θ))) :
    outgoingEquation k K N a u := by
  intro s θ
  let v := u s θ
  have hi (x : Plane) : (∫ y, K ‖x-y‖ * M s v y ∂μ) =
      ∫ y, K ‖x-y‖ * (multiplier N a s y * v y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hM s v] with y hy
    rw [hy]
  filter_upwards [Lp.coeFn_add (planeWave point_measurable k θ) (G (M s v)),
    planeWave_value (μ := μ) point_measurable k θ, phase_agrees θ,
    hrep (M s v)] with x hx hp ht hg
  have hu : u s θ x = planeWave (μ := μ) point_measurable k θ x + G (M s v) x :=
    (congrArg (fun y : Field μ => y x) (he s θ)).trans hx
  rw [hp,ht,hg,hi] at hu
  exact hu

/-- Lemma 5.8, support radius 1/4. The sign of b is unrestricted.
The real window includes its upper endpoint. The statement is for the
two actual media Angular.medium N (±b/N^m), with a common radial kernel
that includes the k² factor. No rotation, multiplier or field family is
an argument of this theorem. -/
theorem disk_pair {N : ℕ} (hN : 1 ≤ N) {k : ℝ}
    (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {m b C : ℝ} (hm : 2 ≤ m) (hC : 0 ≤ C) (hlarge : 2*C*|b| ≤ N)
    {G : Operator (Field μ)} {K : ℝ → ℂ}
    (hrep : ∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, K ‖x-y‖ * v y ∂μ)
    (hker : Measurable K) (hG : ‖G‖ ≤ C*k) :
    let a := b/(N:ℝ)^m
    ∃ u : Bool → ℝ → Field μ, (∀ s, Continuous (u s)) ∧ outgoingEquation k K N a u ∧
      let F := fun β α => physicalKernel k N a u false β α - physicalKernel k N a u true β α
      Integrable (fun z : ℝ × ℝ => ‖F z.1 z.2‖^2) (arc.prod arc) ∧
      continuousError F ≤
        64*Real.pi*(k*Real.sqrt k / Real.sqrt (8*Real.pi))*(|b|/(N:ℝ)^m)*area μ*
          (Real.exp 1/4)^(truncation N) := by
  let a := b/(N:ℝ)^m
  have ha : |a| = |b|/(N:ℝ)^m := by
    rw [show a = b/(N:ℝ)^m by rfl,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^m)]
  obtain ⟨U,hU⟩ := rotation_operator N
  choose M hM using multiplication_operator N a
  have hrad (r : ℝ) : |radialFactor a r| ≤ |b|/(N:ℝ)^m := (factor_bound a r).trans_eq ha
  have hmul (s : Bool) (v : Field μ) :
      ∀ᵐ x ∂μ, M s v x = signedValue (fun z => mode N (radialFactor a) (point z)) s x * v x := by
    filter_upwards [hM s v,domain_ae] with x hx hd
    rw [hx,multiplier_agrees N a s hd]
  have hfree (v : Field μ) :
      ∀ᵐ x ∂μ, G v x = ∫ y, K ‖point x - point y‖ * v y ∂μ := by
    filter_upwards [hrep v,domain_ae] with x hx hd
    rw [hx]
    apply integral_congr_ae
    filter_upwards [domain_ae] with y hy
    rw [distance_agrees hd hy]
  have hmeas (x : Plane) :
      AEStronglyMeasurable (fun y => K ‖point x-point y‖) μ :=
    (hker.comp (measurable_const.sub point_measurable).norm).aestronglyMeasurable
  obtain ⟨u,hu,he,hb⟩ := disk_measurement hN hk hK point_measurable radius
    (spin_preserves N) (spin_point N) hm (abs_nonneg b) hC hlarge (radialFactor a) hrad
    hU (K := K) hfree hmeas hG hmul
  refine ⟨u,hu,original_equation hrep hM he,?_⟩
  simp only [kernel_eq k N a u hM] at hb
  exact hb

theorem recover_operator {k a : ℝ} {N : ℕ}
    {G : Operator (Field μ)} {K : ℝ → ℂ}
    (hrep : ∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, K ‖x-y‖ * v y ∂μ)
    {M : Bool → Operator (Field μ)}
    (hM : ∀ s v, ∀ᵐ x ∂μ, M s v x = multiplier N a s x * v x)
    {u : Bool → ℝ → Field μ} (he : outgoingEquation k K N a u) (s : Bool) (θ : ℝ) :
    u s θ = planeWave point_measurable k θ + G (M s (u s θ)) := by
  apply Lp.ext
  let v := u s θ
  have hi (x : Plane) : (∫ y, K ‖x-y‖ * M s v y ∂μ) =
      ∫ y, K ‖x-y‖ * (multiplier N a s y * v y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hM s v] with y hy
    rw [hy]
  filter_upwards [Lp.coeFn_add (planeWave point_measurable k θ) (G (M s v)),
    planeWave_value (μ := μ) point_measurable k θ,phase_agrees θ,
    hrep (M s v),he s θ] with x hx hp ht hg hu
  change u s θ x = (planeWave (μ := μ) point_measurable k θ + G (M s v) : Field μ) x
  rw [hx,Pi.add_apply,hp,ht,hg,hi]
  exact hu

theorem unique_angles {k a : ℝ} {N : ℕ}
    {G : Operator (Field μ)} {K : ℝ → ℂ}
    (hrep : ∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, K ‖x-y‖ * v y ∂μ)
    (hsmall : ‖G‖*|a| ≤ 1/2)
    {u v : Bool → ℝ → Field μ} (hu : outgoingEquation k K N a u)
    (hv : outgoingEquation k K N a v) : u = v := by
  choose M hM using multiplication_operator N a
  have hmul (s : Bool) (w : Field μ) :
      ∀ᵐ x ∂μ, M s w x = signedValue (fun z => mode N (radialFactor a) (point z)) s x * w x := by
    filter_upwards [hM s w,domain_ae] with x hx hd
    rw [hx,multiplier_agrees N a s hd]
  have hb := physical_multiplier hmul (abs_nonneg a) (factor_bound a)
  funext s θ
  have he₁ := recover_operator hrep hM hu s θ
  have he₂ := recover_operator hrep hM hv s θ
  apply sub_eq_zero.mp
  apply unique_small hb hsmall s
  rw [map_sub,map_sub]
  exact (congrArg₂ (fun x y : Field μ => x-y) he₁ he₂).trans (by abel)

def observation (k : ℝ) (N : ℕ) (a : ℝ) (u : Bool → ℝ → Field μ) :=
  continuousError (fun β α =>
    physicalKernel k N a u false β α - physicalKernel k N a u true β α)

theorem any_solution {N : ℕ} (hN : 1 ≤ N) {k : ℝ}
    (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {m b C : ℝ} (hm : 2 ≤ m) (hC : 0 ≤ C) (hlarge : 2*C*|b| ≤ N)
    {G : Operator (Field μ)} {K : ℝ → ℂ}
    (hrep : ∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, K ‖x-y‖ * v y ∂μ)
    (hker : Measurable K) (hG : ‖G‖ ≤ C*k)
    {u : Bool → ℝ → Field μ} (hu : outgoingEquation k K N (b/(N:ℝ)^m) u) :
    observation k N (b/(N:ℝ)^m) u ≤
      64*Real.pi*(k*Real.sqrt k / Real.sqrt (8*Real.pi))*(|b|/(N:ℝ)^m)*area μ*
        (Real.exp 1/4)^(truncation N) := by
  obtain ⟨v,_,hv,_,hb⟩ := disk_pair hN hk hK hm hC hlarge hrep hker hG
  have hs : ‖G‖*|b/(N:ℝ)^m| ≤ 1/2 := by
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^m)]
    exact absorb_real_power hN hK hm (abs_nonneg b) hC hlarge hG
  rw [unique_angles hrep hs hu hv]
  exact hb

/-- A single majorant for every real power. The coefficient is chosen
before N. This proof uses positivity of one term of the real exponential
series and retains the ceiling in the angular truncation. -/
theorem geometric_power (P : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 1 ≤ N →
      (Real.exp 1/4)^(truncation N) ≤ B * (N:ℝ)^(-P) := by
  let q := Real.exp 1 / 4
  let t := (1-q)/2
  have hq : 0 < q := finite_ratio.1
  have ht : 0 < t := half_pos (sub_pos.mpr finite_ratio.2)
  let d := ⌈P⌉₊
  have hd : 0 < (d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
  refine ⟨(d.factorial:ℝ)/t^d,by positivity,?_⟩
  intro N hN
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hl : (N:ℝ) ≤ 2*(truncation N:ℝ) := by
    exact_mod_cast (show N ≤ 2*truncation N by unfold truncation; omega)
  have hgeo : q^(truncation N) ≤ Real.exp (-(t*N)) := by
    have he : q ≤ Real.exp (q-1) := by linarith [Real.add_one_le_exp (q-1)]
    refine (pow_le_pow_left₀ hq.le he (truncation N)).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h₀ := mul_le_mul_of_nonneg_left hl ht.le
    unfold t at *
    linarith
  have hs := positive_series (t*N)
  have hterm : (t*N)^d / (d.factorial:ℝ) ≤ Real.exp (t*N) :=
    (hs.summable.le_tsum d (fun i _ => by positivity)).trans_eq hs.tsum_eq
  have hNp : (N:ℝ)^P ≤ (N:ℝ)^d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (Nat.le_ceil _)
  rw [Real.rpow_neg hn'.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hn' _)]
  refine (mul_le_mul hgeo hNp (Real.rpow_nonneg hn'.le _) (Real.exp_pos _).le).trans ?_
  rw [Real.exp_neg,inv_mul_eq_div,div_le_div_iff₀ (Real.exp_pos _) (pow_pos ht _)]
  exact (le_of_eq (by rw [← mul_pow,mul_comm] : (N:ℝ)^d*t^d = (t*N)^d)).trans
    (((div_le_iff₀ hd).mp hterm).trans_eq (by ring))

theorem uniform_frequency {N : ℕ} (hN : 1 ≤ N) {k : ℝ}
    (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1) {m : ℝ} (hm : 2 ≤ m) :
    k*Real.sqrt k / Real.sqrt (8*Real.pi) ≤ (N:ℝ)^m := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hkn : k ≤ (N:ℝ) := hK.trans
    ((le_of_eq (by unfold ratio; ring : 2*(N:ℝ)/Real.exp 1 = ratio*N)).trans
      (mul_le_of_le_one_left hn'.le ratio_lt.le))
  have h₁ : 1 ≤ Real.sqrt (8*Real.pi) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 8*Real.pi by linarith [Real.pi_gt_three])
  have h₂ : Real.sqrt k ≤ (N:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hn'.le,by nlinarith⟩
  calc
    _ ≤ k * Real.sqrt k := div_le_self (by positivity) h₁
    _ ≤ (N:ℝ)*(N:ℝ) := mul_le_mul hkn h₂ (Real.sqrt_nonneg _) hn'.le
    _ = (N:ℝ)^2 := by ring
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num <;> exact hm)

/-- Uniformity over b, m, k and the choice of solution is explicit.
The threshold only uses the common amplitude and free resolvent bounds.
The constant of the decay estimate does not depend on a choice of k. -/
theorem rapid (P : ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 1 ≤ N → 2*C*B ≤ N →
      ∀ m : ℝ, 2 ≤ m → ∀ b : ℝ, |b| ≤ B →
      ∀ k : ℝ, 0 < k → k ≤ 2*N/Real.exp 1 →
      ∀ (G : Operator (Field μ)) (K : ℝ → ℂ),
      (∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, K ‖x-y‖ * v y ∂μ) →
      Measurable K → ‖G‖ ≤ C*k →
      ∀ u : Bool → ℝ → Field μ, outgoingEquation k K N (b/(N:ℝ)^m) u →
        observation k N (b/(N:ℝ)^m) u ≤ D*|b| * (N:ℝ)^(-P) := by
  obtain ⟨D,hD,htail⟩ := geometric_power P
  have ha := positive_area
  refine ⟨64*Real.pi*area μ*D,by positivity,?_⟩
  intro N hN hlarge m hm b hb k hk hK G K hrep hker hG u hu
  have hl := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*C)).trans hlarge
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpow := Real.rpow_pos_of_pos hn m
  refine (any_solution hN hk hK hm hC hl hrep hker hG hu).trans ?_
  calc
    _ ≤ 64*Real.pi*(N:ℝ)^m*(|b|/(N:ℝ)^m)*area μ*(D*(N:ℝ)^(-P)) := by
      have hb' := uniform_frequency hN hk hK hm
      have ht := htail N hN
      gcongr
    _ = _ := by field_simp <;> ring

#print axioms mem_domain
#print axioms domain_measurable
#print axioms domain_ae
#print axioms positive_area
#print axioms point_measurable
#print axioms radius
#print axioms phase_agrees
#print axioms distance_agrees
#print axioms spin_preserves
#print axioms spin_point
#print axioms factor_bound
#print axioms mode_agrees
#print axioms zero_off_disk
#print axioms multiplier_agrees
#print axioms multiplier_norm
#print axioms multiplier_measurable
#print axioms rotation_operator
#print axioms multiplication_operator
#print axioms kernel_eq
#print axioms original_equation
#print axioms disk_pair
#print axioms recover_operator
#print axioms unique_angles
#print axioms any_solution
#print axioms geometric_power
#print axioms uniform_frequency
#print axioms rapid

end Helmholtz.Optimality.AngularParity.Disk
end
