import Helmholtz.P1RayTests
import Helmholtz.OpticalComparison

/-!
Paper: Lemma 5.5, lines 1678–1684, using Lemma 5.3, lines 1560–1584.
Classification C. The signed first variation is an outstanding geometric
input. It concerns the derivative of the actual travel-time gap in the
same endpoint coordinates used in the two-medium rigidity estimate.
-/

noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data Helmholtz.Simple Helmholtz.Simple.OpticalComparison
open MeasureTheory Set Filter Metric
open scoped Real Topology

/-- Only perturbations inside the unit disk preserve Medium.exterior. -/
theorem test_supported (i : Test 1) : Supported i.val := by
  obtain ⟨f,_,_,hs,he⟩ := i.property
  filter_upwards [he] with x hx
  intro h
  rw [hx]
  by_contra hn
  have hm := hs (subset_closure (show x ∈ Function.support f from hn))
  rw [mem_ball,dist_zero_right] at hm
  exact h.not_gt hm

theorem test_energy {b : ℝ} (hb : 1 < b) (i : Test 1) :
    ‖i.val‖^2 = ∫ x, ‖i.val x‖^2 ∂area b := by
  have hi : ‖i.val‖^2 = ∫ x, ‖i.val x‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) i.val i.val
  rw [hi]
  unfold area
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [test_supported i] with x hx
  by_cases h : x ∈ ball (0:Plane) b
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    simp only [mem_ball,dist_zero_right,not_lt] at h
    simp [hx (hb.le.trans h)]

/-- The neighborhood can depend on the direction. The size bound one
does not, which is essential before taking the derivative. -/
theorem small_direction (b : ℝ) (i : Test 1) :
    ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), ∀ᵐ x ∂area b, |t * i.val x| ≤ 1 := by
  obtain ⟨f,hf,_,_,he⟩ := i.property
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Plane) b).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hm : Tendsto (fun t : ℝ => |t| * M) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa using ht.abs.mul_const M
  filter_upwards [hm.eventually (Iio_mem_nhds zero_lt_one)] with t ht'
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_ball] with x hx h
  have hfx := hM x (ball_subset_closedBall h)
  rw [Real.norm_eq_abs] at hfx
  rw [abs_mul,hx]
  exact (mul_le_mul_of_nonneg_left hfx (abs_nonneg _)).trans (le_of_lt ht')

/-- The speed denominator is controlled before division by t². -/
theorem speed_lower {a d : Medium} {b U t : ℝ} (hb : 1 < b)
    (hu : ∀ x ∈ closedBall (0 : Plane) b, a.n x + 1 ≤ U) (i : Test 1)
    (hpert : ∀ᵐ x ∂area b, d.n x = a.n x + t * i.val x)
    (hsmall : ∀ᵐ x ∂area b, |t * i.val x| ≤ 1) :
    t^2 * ‖i.val‖^2 ≤ 4 * U * ‖opticalL2 d b - opticalL2 a b‖^2 := by
  let W := opticalL2 d b - opticalL2 a b
  have hw : ‖W‖^2 = ∫ x, ‖W x‖^2 ∂area b := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) W W
  have hi : Integrable (fun x => ‖i.val x‖^2) (area b) :=
    (Lp.memLp i.val).norm.integrable_sq.restrict
  rw [test_energy hb, hw, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae (hi.const_mul _) ((Lp.memLp W).norm.integrable_sq.const_mul _) ?_
  filter_upwards [hpert,hsmall,ae_restrict_mem measurableSet_ball,
    Lp.coeFn_sub (opticalL2 d b) (opticalL2 a b),
    (speed_mem d b).coeFn_toLp,(speed_mem a b).coeFn_toLp] with x hp hs hx hsub hd ha
  have ha' : speed a x ^ 2 = a.n x := Real.sq_sqrt (a.pos x).le
  have hd' : speed d x ^ 2 = d.n x := Real.sq_sqrt (d.pos x).le
  have hm : (speed d x + speed a x)^2 ≤ 4 * U := by
    nlinarith only [ha',hd',hu x (ball_subset_closedBall hx),hp,(abs_le.mp hs).2,
      sq_nonneg (speed d x - speed a x)]
  have he : t * i.val x = (speed d x + speed a x) * (speed d x - speed a x) := by
    nlinarith only [hp,hd',ha']
  change t^2 * ‖i.val x‖^2 ≤ 4 * U * ‖W x‖^2
  unfold W
  rw [hsub,Pi.sub_apply,opticalL2,opticalL2,hd,ha,Real.norm_eq_abs,sq_abs,
    Real.norm_eq_abs,sq_abs,← mul_pow,he,mul_pow]
  exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)

/-- Identification of the two endpoint measures. On each factor [0,L)
and (0,L] differ by a null set, so no factor involving b is lost. -/
theorem endpoint_energy {b : ℝ} (hb : 1 < b) {g : ℝ → ℝ → ℝ} (Y : OutData b)
    (hy : ∀ᵐ x ∂boundaryMeasure b, Y x = g x.1 x.2) :
    periodSq (period b) g = ‖Y‖^2 := by
  let f := fun p : ℝ × ℝ => g p.1 p.2 ^ 2
  have he : (fun p => ‖Y p‖^2) =ᵐ[boundaryMeasure b] f := by
    filter_upwards [hy] with p hp
    simp only [hp,Real.norm_eq_abs,sq_abs,f]
  have hi := (Lp.memLp Y).norm.integrable_sq.congr he
  have hY : ‖Y‖^2 = ∫ p, ‖Y p‖^2 ∂boundaryMeasure b := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) Y Y
  have hL : 0 ≤ period b := by unfold period; positivity
  rw [hY, integral_congr_ae he]
  unfold periodSq box
  simp only [intervalIntegral.integral_of_le hL,← integral_Ico_eq_integral_Ioc]
  exact (setIntegral_prod (μ := volume) (ν := volume)
    (s := Ico 0 (period b)) (t := Ico 0 (period b)) f hi).symm

/-- The base geometry is fixed before choosing a direction. Each
perturbed speed is tied to a full small punctured interval and to its
own minimizing rays. D is the endpoint derivative of the first variation
multiplied by two, as required by the manuscript. No lower estimate is
part of this input. -/
def GeometricVariation (b : ℝ) (a : Medium) (D : Test 1 → OutData b) : Prop :=
  ∃ (γ : OpticalComparison.Rays) (p : OpticalComparison.Boundary),
    Minimizing b a γ ∧ Joint γ ∧ Incoming b (travel a γ) p ∧ Santalo b a γ p ∧
    ∀ i : Test 1, ∃ (d : ℝ → Medium) (η : ℝ → OpticalComparison.Rays)
        (q : ℝ → OpticalComparison.Boundary) (Y : ℝ → OutData b),
      (∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ),
        (∀ᵐ x ∂(volume : Measure Plane), (d t).n x = a.n x + t * i.val x) ∧
        Minimizing b (d t) (η t) ∧ Joint (η t) ∧
        Incoming b (travel (d t) (η t)) (q t) ∧ Santalo b (d t) (η t) (q t) ∧
        FlatDiagonal b (gap (d t) a (η t) γ) ∧
        Continuous (Function.uncurry (tangent (gap (d t) a (η t) γ))) ∧
        (∀ᵐ x ∂boundaryMeasure b, Y t x =
          deriv (fun s => gap (d t) a (η t) γ s x.2) x.1)) ∧
      Tendsto (fun t : ℝ => t⁻¹ • Y t) (𝓝[≠] (0:ℝ)) (𝓝 ((2:ℝ)⁻¹ • D i))

/-- Paper 1678–1682. Quadratic optical rigidity for d=a+t*i
yields the desired linearized estimate. The constant is U/(2π),
where U controls the two squared optical speeds. -/
theorem linearized_bound {b : ℝ} (hb : 1 < b) {a : Medium} {D : Test 1 → OutData b}
    (hv : GeometricVariation b a D) :
    ∃ M : ℝ, ∀ i : Test 1, ‖i.val‖^2 ≤ M * ‖D i‖^2 := by
  obtain ⟨γ,p,ha,hj,hp,hs,hdir⟩ := hv
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Plane) b).exists_bound_of_continuousOn
    a.cont.continuousOn
  let U := |K|+1
  have hu : 0 < U := by unfold U; positivity
  have hU (x : Plane) (hx : x ∈ closedBall (0 : Plane) b) : a.n x + 1 ≤ U := by
    have hl := hK x hx
    rw [Real.norm_eq_abs] at hl
    unfold U
    linarith [le_abs_self (a.n x),le_abs_self K]
  refine ⟨U / (2 * π), ?_⟩
  intro i
  obtain ⟨d,η,q,Y,hg,hlim⟩ := hdir i
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
  have hbound : 2 * π * ‖i.val‖^2 ≤ 4 * U * ‖(2:ℝ)⁻¹ • D i‖^2 := by
    apply ge_of_tendsto ((hlim.norm.pow 2).const_mul (4 * U))
    filter_upwards [hg, ht, small_direction b i] with t h ht' hsmall
    obtain ⟨he,hd,hj',hq,hs',hz,hcont,hy⟩ := h
    have hlo := speed_lower (d := d t) hb hU i (ae_restrict_of_ae he) hsmall
    have hhi := optical_rigidity hb hd ha hj' hj hq hp hs' hs hz hcont
    rw [endpoint_energy hb (Y t) (g := fun s u =>
      deriv (fun x => gap (d t) a (η t) γ x u) s) hy] at hhi
    change 2 * π * ‖i.val‖^2 ≤ 4 * U * ‖t⁻¹ • Y t‖^2
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,← div_eq_inv_mul,
      ← mul_div_assoc, le_div_iff₀ (sq_pos_of_ne_zero ht')]
    calc
      _ = 2 * π * (t^2 * ‖i.val‖^2) := by ring
      _ ≤ 2 * π * (4 * U * ‖opticalL2 (d t) b - opticalL2 a b‖^2) :=
        mul_le_mul_of_nonneg_left hlo (by positivity)
      _ = 4 * U * (2 * π * ‖opticalL2 (d t) b - opticalL2 a b‖^2) := by ring
      _ ≤ 4 * U * ‖Y t‖^2 := mul_le_mul_of_nonneg_left hhi (by positivity)
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hbound
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * π)]
  nlinarith only [hbound]

/-- Fourier coordinates in H¹, with exactly the same 2π convention
as the negative norm. -/
def HOneCoordinate (v : Contrast) (g : State) : Prop :=
  ∀ᵐ ξ ∂(volume : Measure Plane), g ξ = weight ξ • freq v ξ

theorem hOne_coordinate_exists {v : Contrast} (hv : InHOne v) :
    ∃ g : State, HOneCoordinate v g := by
  let f := fun ξ : Plane => weight ξ • freq v ξ
  have hf : Measurable f :=
    weight_continuous.measurable.smul (Lp.stronglyMeasurable (freq v)).measurable
  have hm : MemLp f 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr ?_
    refine Integrable.congr hv ?_
    filter_upwards with ξ
    simp only [f,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact ⟨hm.toLp f,hm.coeFn_toLp⟩

def SmoothGraph : Set (Contrast × State) :=
  {x | ∃ i : Test 1, i.val = x.1 ∧ HOneCoordinate i.val x.2}

/-- The remaining density assertion is purely Euclidean. It mentions
neither the family of metrics nor the ray transform. -/
def DiscDensity : Prop :=
  ∀ (v : Contrast) (g : State), Supported v → HOneCoordinate v g →
    (v,g) ∈ closure SmoothGraph

def TangentialControl {b : ℝ} (D : Test 1 → OutData b) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (i j : Test 1) (g h : State),
    HOneCoordinate i.val g → HOneCoordinate j.val h →
    dist (D i) (D j) ≤ C * dist g h

/-- Lines 1682–1684. D need only be controlled on smooth functions.
A Cauchy argument produces its endpoint L² limit without assuming
convergence of any differentiated ray data. -/
theorem density_of_control {b : ℝ} {J : Contrast → InData b} {D : Test 1 → OutData b}
    (hdisc : DiscDensity) (hj : ContinuousOn J {v | Supported v})
    (hd : TangentialControl D)
    (v : Contrast) (hv : Supported v) (hreg : InHOne v) :
    ∃ (i : ℕ → Test 1) (d : OutData b),
      Tendsto (fun k => (i k).val) atTop (𝓝 v) ∧
      Tendsto (fun k => J (i k).val) atTop (𝓝 (J v)) ∧
      Tendsto (fun k => D (i k)) atTop (𝓝 d) := by
  obtain ⟨g,hg⟩ := hOne_coordinate_exists hreg
  obtain ⟨x,hx,hlim⟩ := mem_closure_iff_seq_limit.mp (hdisc v g hv hg)
  have hs (k : ℕ) : ∃ i : Test 1, i.val = (x k).1 ∧ HOneCoordinate i.val (x k).2 := hx k
  choose i hi hgi using hs
  rw [nhds_prod_eq] at hlim
  have hi' : Tendsto (fun k => (i k).val) atTop (𝓝 v) :=
    hlim.fst.congr' (Eventually.of_forall fun k => (hi k).symm)
  have ht : Tendsto (fun k => (i k).val) atTop (𝓝[{u | Supported u}] v) :=
    tendsto_nhdsWithin_iff.mpr ⟨hi',Eventually.of_forall fun k => test_supported (i k)⟩
  obtain ⟨C,hC,hbound⟩ := hd
  have hc : CauchySeq (fun k => D (i k)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hlim.snd.cauchySeq (ε/C) (by positivity)
    refine ⟨N,?_⟩
    intro m hm n hn
    refine (hbound (i m) (i n) _ _ (hgi m) (hgi n)).trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp (hN m hm n hn)
  obtain ⟨d,hd'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨i,d,hi',(hj v hv).tendsto.comp ht,hd'⟩

/-- Return the original geometric interface using the same optical
rays and J throughout. Normal kernel estimates, geometric variation
and action on enlarged tests remain explicit obligations. -/
theorem ray_input_of_variation {S : Set Medium} (hne : S.Nonempty) {r b : ℝ}
    (hr : 1 < r) (hrb : r < b)
    {A : Type*} [MetricSpace A] [CompactSpace A] (F : A → Medium)
    (cover : S ⊆ range F)
    (J : Medium → Contrast → InData b) (N : A → Test r → State)
    (D : A → Test 1 → OutData b)
    {u : Helmholtz.Interfaces.Rays} {τ : ExitTimes}
    (hsimple : SimpleFamily S) (hrays : OpticalRays S b u τ)
    (hrep : RayRepresentation S b u τ J)
    {L B : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ B)
    (hnormal : ∀ n ∈ S, ∀ v : Contrast, Supported v → ∃ w : Contrast, ∃ R : ℝ,
      (∀ᵐ x ∂(volume : Measure Plane), w x = (Real.sqrt (Real.sqrt (n.n x)))⁻¹ * v x) ∧
      negativeHalf v ≤ L * negativeHalf w ∧
      ‖J n v‖^2 = 2 * (∫ ξ, riesz w ξ) + R ∧ |R| ≤ B * ‖down v‖^2)
    (hcont : ∀ i : Test r, Continuous (fun a => N a i))
    (hforw : ∀ i : Test r, Continuous (fun a => J (F a) i.val))
    (hpair : ∀ a, ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N a i) = inner ℝ (J (F a) v) (J (F a) i.val))
    (hreg : ∀ a, ∀ z ∈ Limits, (∀ i, inner ℝ z (N a i) = 0) →
      ∃ v : Contrast, Supported v ∧ down v = z ∧ InHOne v)
    (hdisc : DiscDensity)
    (hj : ∀ a, ContinuousOn (J (F a)) {v | Supported v})
    (hd : ∀ a, TangentialControl (D a))
    (hadj : ∀ a, ∃ V : Set (OutData b), Dense V ∧ ∀ g ∈ V, ∃ h : InData b,
      ∀ i : Test 1, inner ℝ (D a i) g = inner ℝ (J (F a) i.val) h)
    (hgeom : ∀ a, GeometricVariation b (F a) (D a)) :
    RayInput S b u τ J := by
  refine ⟨hsimple,hrays,hrep,?_⟩
  exact uniform_ray_bound hne hr hrb F cover J N D true_cutoff hl hb (by
    intro n hn v hv
    obtain ⟨w,R,hw,hrest⟩ := hnormal n hn v hv
    exact ⟨w,R,hw,weighted_riesz_integrable hv hw,hrest⟩) hcont hforw hpair hreg
    (fun a => density_of_control hdisc (hj a) (hd a)) hadj
    (fun a => linearized_bound (hr.trans hrb) (hgeom a))

#print axioms test_supported
#print axioms test_energy
#print axioms small_direction
#print axioms speed_lower
#print axioms endpoint_energy
#print axioms linearized_bound
#print axioms hOne_coordinate_exists
#print axioms density_of_control
#print axioms ray_input_of_variation

end Helmholtz.Interfaces.RayCompactness
end
