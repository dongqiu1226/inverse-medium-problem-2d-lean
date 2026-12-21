import DiskFarField

/-!
# The measurement obtained from a radiating potential

Class C, Lemma 5.8, low observation frequencies. The far field is
defined by a limit of the actual two-dimensional kernel at radius R.
The proof derives existence, uniqueness, angular normalization and
uniform convergence on every fixed positive compact k-window. Only
the scalar radial asymptotic is an input to the limiting argument.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Concentration

def scattered (H : Helmholtz.Radial.Profile) (k : ℝ) (N : ℕ) (a : ℝ)
    (u : Bool → ℝ → Field μ) (s : Bool) (α : ℝ) (z : Plane) :=
  ∫ y, green H k ‖z-y‖ * (multiplier N a s y * u s α y) ∂μ

def scaledField (H : Helmholtz.Radial.Profile) (k : ℝ) (N : ℕ) (a : ℝ)
    (u : Bool → ℝ → Field μ) (s : Bool) (β α R : ℝ) :=
  (Real.sqrt R:ℂ) * turn (-(k*R)) * scattered H k N a u s α (R • axis β)

def FarField (H : Helmholtz.Radial.Profile) (k : ℝ) (N : ℕ) (a : ℝ)
    (u : Bool → ℝ → Field μ) (F : Bool → ℝ → ℝ → ℂ) :=
  ∀ s β α, Tendsto (scaledField H k N a u s β α) atTop (𝓝 (F s β α))

theorem total_field {H : Helmholtz.Radial.Profile} {k a : ℝ} {N : ℕ}
    {u : Bool → ℝ → Field μ} (hu : outgoingEquation k (green H k) N a u)
    (s : Bool) (α : ℝ) :
    ∀ᵐ x ∂μ, u s α x = turn (k*projection α x) + scattered H k N a u s α x :=
  hu s α

theorem scaled_formula (H : Helmholtz.Radial.Profile) (k : ℝ) (N : ℕ) (a : ℝ)
    (u : Bool → ℝ → Field μ) (s : Bool) (β α R : ℝ)
    {v : Field μ} (hv : ∀ᵐ x ∂μ, v x = multiplier N a s x * u s α x) :
    scaledField H k N a u s β α R = ∫ x, scaledGreen H k R β x * v x ∂μ := by
  rw [scaledField,scattered,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  simp only [hx,scaledGreen,gap,mul_assoc]

theorem limiting_formula (k : ℝ) (N : ℕ) (a : ℝ)
    (u : Bool → ℝ → Field μ) (s : Bool) (β α : ℝ)
    {v : Field μ} (hv : ∀ᵐ x ∂μ, v x = multiplier N a s x * u s α x) :
    physicalKernel k N a u s β α = ∫ x, farGreen k β x * v x ∂μ := by
  rw [physicalKernel,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  simp only [hx,farGreen,projection,mul_assoc]

theorem kernel_row {f : Plane → ℂ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    ∃ g : Field μ, (∀ᵐ x ∂μ, g x = conj (f x)) ∧
      ∀ v : Field μ, (∫ x, f x * v x ∂μ) = inner ℂ g v := by
  have hm : Measurable (fun x => conj (f x)) := by fun_prop
  have hi : MemLp (fun x => conj (f x)) 2 μ := by
    refine MemLp.of_bound hm.aestronglyMeasurable B ?_
    filter_upwards [hb] with x hx
    rwa [Complex.norm_conj]
  let g := hi.toLp _
  have he : ∀ᵐ x ∂μ, g x = conj (f x) := hi.coeFn_toLp
  refine ⟨g,he,?_⟩
  intro v
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx,RCLike.inner_apply]
  simp [mul_comm]

/-- The source norm is L², not an assumed bound on a point value of
the total or scattered field. -/
theorem integrate_error {f g : Plane → ℂ} (hf : Measurable f) (hg : Measurable g)
    {B ε : ℝ} (he : 0 ≤ ε) (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ B) (hd : ∀ᵐ x ∂μ, ‖f x-g x‖ ≤ ε)
    (v : Field μ) :
    ‖(∫ x, f x*v x ∂μ) - ∫ x, g x*v x ∂μ‖ ≤ Real.sqrt (area μ) * ε * ‖v‖ := by
  have ha : ∀ᵐ x ∂μ, ‖f x‖ ≤ ε+B := by
    filter_upwards [hb,hd] with x hx he'
    linarith [norm_sub_norm_le (f x) (g x)]
  obtain ⟨u,hu,h₁⟩ := kernel_row hf ha
  obtain ⟨w,hw,h₂⟩ := kernel_row hg hb
  have h₃ : ∀ᵐ x ∂μ, ‖(u-w) x‖^2 ≤ ε^2 := by
    filter_upwards [Lp.coeFn_sub u w,hu,hw,hd] with x hx hux hwx hdx
    rw [hx,Pi.sub_apply,hux,hwx,← map_sub,Complex.norm_conj]
    exact pow_le_pow_left₀ (norm_nonneg _) hdx _
  have h₄ := Real.sqrt_le_sqrt (norm_sq_bound h₃)
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul area_nonneg,Real.sqrt_sq he] at h₄
  rw [h₁,h₂,← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _))

theorem field_error {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    {k R β α : ℝ} {N : ℕ} {a ε : ℝ} (he : 0 ≤ ε)
    (hg : ∀ x ∈ domain, ‖scaledGreen H k R β x - farGreen k β x‖ ≤ ε)
    {u : Bool → ℝ → Field μ} {s : Bool}
    {v : Field μ} (hv : ∀ᵐ x ∂μ, v x = multiplier N a s x * u s α x) :
    ‖scaledField H k N a u s β α R - physicalKernel k N a u s β α‖ ≤
      Real.sqrt (area μ) * ε * ‖v‖ := by
  have hc := green_measurable d k
  have h₁ : Measurable (scaledGreen H k R β) := by unfold scaledGreen gap; fun_prop
  have h₂ : Measurable (farGreen k β) := by unfold farGreen projection turn; fun_prop
  have h₃ : ∀ᵐ x ∂μ, ‖farGreen k β x‖ ≤ ‖farConstant k‖ := by
    filter_upwards with x
    rw [farGreen,norm_mul,turn_unit,mul_one]
  rw [scaled_formula _ _ _ _ _ _ _ _ _ hv,limiting_formula _ _ _ _ _ _ _ hv]
  exact integrate_error h₁ h₂ he h₃ (domain_ae.mono hg) v

theorem source_norm {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    (h : Helmholtz.Radial.Nicholson H)
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {u : Bool → ℝ → Field μ} (hu : outgoingEquation k (green H k) N (b/(N:ℝ)^m) u)
    (s : Bool) (α : ℝ) :
    ∃ v : Field μ,
      (∀ᵐ x ∂μ, v x = multiplier N (b/(N:ℝ)^m) s x * u s α x) ∧
      ‖v‖ ≤ B*(2*Real.sqrt (area μ)) := by
  let a := b/(N:ℝ)^m
  let f := planeWave (μ := μ) point_measurable k α
  obtain ⟨G,hrep,hg⟩ := free_operator d h hk
  choose M hM using multiplication_operator N a
  have hmul (s : Bool) (w : Field μ) :
      ∀ᵐ x ∂μ, M s w x = signedValue (fun z => mode N (radialFactor a) (point z)) s x * w x := by
    filter_upwards [hM s w,domain_ae] with x hx hd
    rw [hx,multiplier_agrees N a s hd]
  have hbound := physical_multiplier hmul (abs_nonneg a) (factor_bound a)
  have hc := mul_nonneg freeC_nonneg (Real.sqrt_nonneg k)
  have hl : 2*(freeC*Real.sqrt k)*|b| ≤ N :=
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) hc)).trans
      (uniform_threshold hB hlarge hk hK)
  have ha : |a| = |b|/(N:ℝ)^m := by
    unfold a
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^m)]
  have hs : ‖G‖*|a| ≤ 1/2 := by
    rw [ha]
    exact absorb_real_power hN hK hm (abs_nonneg b) hc hl hg
  have he : Equation G (fun _ => f) M (fun t _ => u t α) :=
    fun t _ => recover_operator hrep hM hu t α
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have ha' : |a| ≤ B := by
    rw [ha]
    exact (div_le_self (abs_nonneg _)
      (Real.one_le_rpow hn (by linarith : 0 ≤ m))).trans hb
  have hf : ‖f‖ ≤ Real.sqrt (area μ) := by
    have hh : ‖f‖^2 ≤ area μ * 1 := by
      apply norm_sq_bound
      filter_upwards [planeWave_value (μ := μ) point_measurable k α] with x hx
      unfold f
      rw [hx,turn_unit,one_pow]
    simpa only [Real.sqrt_sq (norm_nonneg _),mul_one] using Real.sqrt_le_sqrt hh
  exact ⟨M s (u s α),hM s _,((M s).le_opNorm _).trans
    (mul_le_mul ((hbound s).trans ha') ((field_bound he hbound hs s 0).trans
      (mul_le_mul_of_nonneg_left hf (by norm_num))) (norm_nonneg _) hB)⟩

/-- Uniform simultaneously in N, b, m, both signs, and all angles. -/
theorem uniform_radiation {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    (h : Helmholtz.Radial.Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {κ K B ε : ℝ} (hκ : 0 < κ) (hK : 0 < K) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ k ∈ Icc κ K, ∀ N : ℕ, 1 ≤ N → (2*freeC*B)^2 ≤ N →
      k ≤ 2*N/Real.exp 1 → ∀ m : ℝ, 2 ≤ m → ∀ b : ℝ, |b| ≤ B →
      let a := b/(N:ℝ)^m
      ∀ u : Bool → ℝ → Field μ, outgoingEquation k (green H k) N a u →
      ∀ (s : Bool) (β α : ℝ),
      ‖scaledField H k N a u s β α R - physicalKernel k N a u s β α‖ ≤ ε := by
  let D := Real.sqrt (area μ) * (B*(2*Real.sqrt (area μ)))
  let δ := ε/(D+1)
  have hd : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [uniform_green hLimit hκ hK hδ] with R hR
  intro k hk N hN hlarge hk' m hm b hb a u hu s β α
  obtain ⟨v,hv,hbnd⟩ := source_norm d h hB hN hlarge hm hb (hκ.trans_le hk.1) hk' hu s α
  refine (field_error d hδ.le (hR k hk β) hv).trans ?_
  calc
    _ ≤ Real.sqrt (area μ)*δ * (B*(2*Real.sqrt (area μ))) :=
      mul_le_mul_of_nonneg_left hbnd (by positivity)
    _ = D*δ := by unfold D; ring
    _ ≤ (D+1)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
    _ = ε := by unfold δ; field_simp

theorem physical_limit {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    (h : Helmholtz.Radial.Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {u : Bool → ℝ → Field μ} (hu : outgoingEquation k (green H k) N (b/(N:ℝ)^m) u) :
    FarField H k N (b/(N:ℝ)^m) u (physicalKernel k N (b/(N:ℝ)^m) u) := by
  intro s β α
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [uniform_radiation d h hLimit hk hk hB (half_pos hε)] with R hR
  rw [dist_eq_norm]
  exact (hR k ⟨le_rfl,le_rfl⟩ N hN hlarge hK m hm b hb u hu s β α).trans_lt
    (half_lt_self hε)

theorem far_unique {H : Helmholtz.Radial.Profile} {k a : ℝ} {N : ℕ}
    {u : Bool → ℝ → Field μ} {F G : Bool → ℝ → ℝ → ℂ}
    (hF : FarField H k N a u F) (hG : FarField H k N a u G) : F = G := by
  funext s β α
  exact tendsto_nhds_unique (hF s β α) (hG s β α)

#print axioms total_field
#print axioms scaled_formula
#print axioms limiting_formula
#print axioms kernel_row
#print axioms integrate_error
#print axioms field_error
#print axioms source_norm
#print axioms uniform_radiation
#print axioms physical_limit
#print axioms far_unique

end Helmholtz.Optimality.AngularParity.Disk
end
