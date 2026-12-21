import DiskSingularity
import NicholsonZero

/-!
# A radial free operator from the order-zero Nicholson estimate

Class C, Lemma 5.8. This proof only needs a coarser local free bound
C k^(3/2) on the fixed support disk. It does not assert the high-frequency
resolvent estimate C k. The full frequency interval 0 < k ≤ 2N/e is kept.
The angular example uses real m ≥ 2 and a whole family |b| ≤ B.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Concentration

/-- The diagonal value is assigned separately. A change there is
irrelevant to the volume operator, as proved below. -/
def green (H : Helmholtz.Radial.Profile) (k r : ℝ) : ℂ :=
  if r = 0 then 0 else ((k:ℂ)^2 * Complex.I / 4) * H 0 |k*r|

def strength (k : ℝ) := k*Real.sqrt k/2
def freeC := Real.sqrt (area μ) * Real.sqrt mass / 2

theorem freeC_nonneg : 0 ≤ freeC := by unfold freeC; positivity

theorem diagonal_null (x : Plane) : ∀ᵐ y ∂μ, ‖x-y‖ ≠ 0 := by
  have hv : ∀ᵐ y : Plane ∂volume, y ≠ x :=
    ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_of_ae hv] with y hy
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm)

theorem free_formula {H : Helmholtz.Radial.Profile} {k : ℝ} (hk : 0 < k)
    (x : Plane) (v : Field μ) :
    (∫ y, green H k ‖x-y‖ * v y ∂μ) =
      ∫ y, (((k:ℂ)^2 * Complex.I / 4) * H 0 (k*‖x-y‖)) * v y ∂μ := by
  apply integral_congr_ae
  filter_upwards [diagonal_null x] with y hy
  rw [green,if_neg hy,abs_of_nonneg (mul_nonneg hk.le (norm_nonneg _))]

theorem green_measurable {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    (k : ℝ) : Measurable (green H k) := by
  have hh : Measurable (fun r : ℝ => H 0 |k*r|) :=
    (Helmholtz.Radial.zero_measurable d).comp (measurable_const.mul measurable_id)
  exact Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const
    (measurable_const.mul hh)

theorem green_bound {H : Helmholtz.Radial.Profile} (h : Helmholtz.Radial.Nicholson H)
    {k : ℝ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) :
    ‖green H k r‖^2 ≤ strength k^2 * r⁻¹ := by
  by_cases hz : r = 0
  · simp [green,hz]
  have hr' := lt_of_le_of_ne hr (Ne.symm hz)
  have ht := mul_pos hk hr'
  have hb := Helmholtz.Radial.zero_decay h ht
  rw [green,if_neg hz,abs_of_pos ht,norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one,
    norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le,Complex.norm_ofNat]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ k^2/4)) 2).trans_eq ?_
  unfold strength
  rw [mul_pow,div_pow,div_pow,Real.sq_sqrt ht.le,div_pow,mul_pow,Real.sq_sqrt hk.le]
  field_simp <;> ring

/-- The functional at x is realized by a genuine L² row of the
conjugate kernel. This avoids a singular point-evaluation operation. -/
theorem row_exists {K : ℝ → ℂ} (hm : Measurable K) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ r : ℝ, 0 ≤ r → ‖K r‖^2 ≤ A^2 * r⁻¹)
    {x : Plane} (hx : x ∈ domain) :
    ∃ w : Field μ, ‖w‖ ≤ A*Real.sqrt mass ∧
      ∀ v : Field μ, (∫ y, K ‖x-y‖ * v y ∂μ) = inner ℂ w v := by
  obtain ⟨hi,hint⟩ := inverse_distance hx
  let f (y : Plane) := conj (K ‖x-y‖)
  have hf : Measurable f := by unfold f; fun_prop
  have hw (y : Plane) : ‖f y‖^2 ≤ A^2 * ‖x-y‖⁻¹ := by
    rw [show f y = conj (K ‖x-y‖) by rfl,Complex.norm_conj]
    exact hb _ (norm_nonneg _)
  have hm₂ : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    refine (hi.const_mul (A^2)).mono' (hf.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hw y
  let w := hm₂.toLp f
  have he : ∀ᵐ y ∂μ, w y = f y := hm₂.coeFn_toLp
  have hn : ‖w‖^2 ≤ A^2 * mass := by
    calc
      _ = ‖inner ℂ w w‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
      _ = ‖∫ y, inner ℂ (w y) (w y) ∂μ‖ := by rw [MeasureTheory.L2.inner_def]
      _ ≤ ∫ y, ‖inner ℂ (w y) (w y)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, A^2 * ‖x-y‖⁻¹ ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
          (hi.const_mul _) ?_
        filter_upwards [he] with y hy
        rw [hy]
        exact (norm_inner_le_norm _ _).trans (by simpa only [pow_two] using hw y)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hint (sq_nonneg _)
  have hr := Real.sqrt_le_sqrt hn
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha] at hr
  refine ⟨w,hr,?_⟩
  intro v
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy,RCLike.inner_apply]
  simp [f,mul_comm]

def applyKernel (K : ℝ → ℂ) (v : Field μ) (x : Plane) :=
  ∫ y, K ‖x-y‖ * v y ∂μ

theorem apply_measurable {K : ℝ → ℂ} (hm : Measurable K) (v : Field μ) :
    Measurable (applyKernel K v) := by
  let g := (Lp.aestronglyMeasurable v).mk v
  have hg : Measurable g := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have ht : (fun y => v y) =ᵐ[μ] g := (Lp.aestronglyMeasurable v).ae_eq_mk
  have he : applyKernel K v = fun x => ∫ y, K ‖x-y‖ * g y ∂μ := by
    funext x
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    rw [hy]
  rw [he]
  have h : Measurable (fun z : Plane × Plane => K ‖z.1-z.2‖ * g z.2) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem radial_operator {K : ℝ → ℂ} (hm : Measurable K) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ r : ℝ, 0 ≤ r → ‖K r‖^2 ≤ A^2 * r⁻¹) :
    ∃ G : Operator (Field μ), (∀ v, ∀ᵐ x ∂μ, G v x = applyKernel K v x) ∧
      ‖G‖ ≤ Real.sqrt (area μ) * (A*Real.sqrt mass) := by
  have hpoint (v : Field μ) : ∀ᵐ x ∂μ, ‖applyKernel K v x‖ ≤ A*Real.sqrt mass*‖v‖ := by
    filter_upwards [domain_ae] with x hx
    obtain ⟨w,hw,he⟩ := row_exists hm ha hb hx
    rw [applyKernel,he]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hmem (v : Field μ) : MemLp (applyKernel K v) 2 μ :=
    MemLp.of_bound (apply_measurable hm v).aestronglyMeasurable _ (hpoint v)
  let F (v : Field μ) := (hmem v).toLp _
  have hF (v : Field μ) : ∀ᵐ x ∂μ, F v x = applyKernel K v x := (hmem v).coeFn_toLp
  let L : Field μ →ₗ[ℂ] Field μ := {
    toFun := F
    map_add' := by
      intro v w
      apply Lp.ext
      filter_upwards [domain_ae,hF (v+w),hF v,hF w,Lp.coeFn_add (F v) (F w)]
        with x hx h₀ hv hw hs
      obtain ⟨g,_,he⟩ := row_exists hm ha hb hx
      simp only [h₀,hs,Pi.add_apply,hv,hw,applyKernel,he,inner_add_right]
    map_smul' := by
      intro c v
      apply Lp.ext
      filter_upwards [domain_ae,hF (c • v),hF v,Lp.coeFn_smul c (F v)]
        with x hx h₀ hv hs
      obtain ⟨g,_,he⟩ := row_exists hm ha hb hx
      change F (c • v) x = (c • F v) x
      simp only [h₀,hs,Pi.smul_apply,hv,applyKernel,he,inner_smul_right,smul_eq_mul] }
  let C := Real.sqrt (area μ) * (A * Real.sqrt mass)
  have hC : 0 ≤ C := by unfold C; positivity
  have hbound (v : Field μ) : ‖L v‖ ≤ C*‖v‖ := by
    have hv : ∀ᵐ x ∂μ, ‖F v x‖^2 ≤ (A*Real.sqrt mass*‖v‖)^2 := by
      filter_upwards [hF v,hpoint v] with x hx h
      rw [hx]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have h := Real.sqrt_le_sqrt (norm_sq_bound hv)
    rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul area_nonneg,
      Real.sqrt_sq (by positivity),← mul_assoc] at h
    exact h
  refine ⟨L.mkContinuous C hbound,hF,?_⟩
  exact (L.mkContinuous C hbound).opNorm_le_bound hC hbound

theorem free_operator {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    (h : Helmholtz.Radial.Nicholson H) {k : ℝ} (hk : 0 < k) :
    ∃ G : Operator (Field μ),
      (∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, green H k ‖x-y‖ * v y ∂μ) ∧
      ‖G‖ ≤ freeC * Real.sqrt k * k := by
  have h₀ : 0 ≤ strength k := by unfold strength; positivity
  obtain ⟨G,hr,hb⟩ := radial_operator (green_measurable d k) h₀
    (fun _ ht => green_bound h hk ht)
  exact ⟨G,hr,hb.trans_eq (by unfold strength freeC; ring)⟩

/-- This larger auxiliary operator estimate changes only the fixed
threshold, from a linear to a quadratic one in the amplitude bound. -/
theorem uniform_threshold {B k : ℝ} {N : ℕ} (hB : 0 ≤ B)
    (hN : (2*freeC*B)^2 ≤ N) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1) :
    2*(freeC*Real.sqrt k)*B ≤ N := by
  have hc := freeC_nonneg
  have hkN : k ≤ (N:ℝ) := hK.trans
    ((le_of_eq (by unfold ratio; ring : 2*(N:ℝ)/Real.exp 1 = ratio*N)).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) ratio_lt.le))
  have h := Real.sqrt_le_sqrt hN
  rw [Real.sqrt_sq (by positivity)] at h
  calc
    _ = (2*freeC*B)*Real.sqrt k := by ring
    _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul h (Real.sqrt_le_sqrt hkN)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)

/-- Explicit simultaneous estimate for the actual two signed media.
For the Hankel profile it remains to instantiate Nicholson and Relations
and to identify the outgoing volume formulation with the paper's PDE. -/
theorem low_frequency {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    (h : Helmholtz.Radial.Nicholson H)
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1) :
    let a := b/(N:ℝ)^m
    ∃ u : Bool → ℝ → Field μ, (∀ s, Continuous (u s)) ∧
      outgoingEquation k (green H k) N a u ∧
      (∀ v, outgoingEquation k (green H k) N a v → v = u) ∧
      Integrable (fun z : ℝ × ℝ =>
        ‖physicalKernel k N a u false z.1 z.2 -
          physicalKernel k N a u true z.1 z.2‖^2) (arc.prod arc) ∧
      observation k N a u ≤
        64*Real.pi*(k*Real.sqrt k / Real.sqrt (8*Real.pi))*(|b|/(N:ℝ)^m)*area μ*
          (Real.exp 1/4)^(truncation N) := by
  obtain ⟨G,hrep,hg⟩ := free_operator d h hk
  have hc : 0 ≤ freeC * Real.sqrt k := mul_nonneg freeC_nonneg (Real.sqrt_nonneg _)
  have ht := uniform_threshold hB hlarge hk hK
  have hl := (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hc)).trans ht
  obtain ⟨u,hu,he,hi,herr⟩ := disk_pair hN hk hK hm hc hl hrep (green_measurable d k) hg
  have hs : ‖G‖*|b/(N:ℝ)^m| ≤ 1/2 := by
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^m)]
    exact absorb_real_power hN hK hm (abs_nonneg b) hc hl hg
  exact ⟨u,hu,he,fun _ hv => unique_angles hrep hs hv he,hi,herr⟩

/-- Uniform all-orders corollary. The same constant works for all
profiles satisfying the two stated radial identities, not only one.
In particular P, the amplitude cap and the threshold precede every k. -/
theorem low_frequency_rapid (P : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 1 ≤ N → (2*freeC*B)^2 ≤ N →
      ∀ m : ℝ, 2 ≤ m → ∀ b : ℝ, |b| ≤ B →
      ∀ k : ℝ, 0 < k → k ≤ 2*N/Real.exp 1 →
      ∀ H : Helmholtz.Radial.Profile, Helmholtz.Radial.Relations H →
      Helmholtz.Radial.Nicholson H →
      ∀ u, outgoingEquation k (green H k) N (b/(N:ℝ)^m) u →
        observation k N (b/(N:ℝ)^m) u ≤ D * |b| * (N:ℝ)^(-P) := by
  obtain ⟨D,hD,htail⟩ := geometric_power P
  have ha := positive_area
  refine ⟨64*Real.pi*area μ*D,by positivity,?_⟩
  intro N hN hlarge m hm b hb k hk hK H d h u hu
  obtain ⟨v,_,_,huniq,_,herr⟩ := low_frequency d h hB hN hlarge hm hb hk hK
  rw [huniq u hu]
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpow := Real.rpow_pos_of_pos hn m
  refine herr.trans ?_
  calc
    _ ≤ 64*Real.pi*(N:ℝ)^m*(|b|/(N:ℝ)^m)*area μ*(D*(N:ℝ)^(-P)) := by
      have hb' := uniform_frequency hN hk hK hm
      have ht := htail N hN
      gcongr
    _ = _ := by field_simp <;> ring

#print axioms freeC_nonneg
#print axioms diagonal_null
#print axioms free_formula
#print axioms green_measurable
#print axioms green_bound
#print axioms row_exists
#print axioms apply_measurable
#print axioms radial_operator
#print axioms free_operator
#print axioms uniform_threshold
#print axioms low_frequency
#print axioms low_frequency_rapid

end Helmholtz.Optimality.AngularParity.Disk
end
