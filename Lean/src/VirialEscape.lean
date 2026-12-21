import ProfileDistance

/- Lemmas 5.8 and 5.9, a sufficient estimate for small signed
perturbations. Class C. The normalization here is H(x,p)=|p|²/m(x).
The result quantifies over all Hamilton paths on ℝ. Construction of a
global solution is independent of this estimate. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

def energy (m : Plane → ℝ) (X P : ℝ → Plane) (t : ℝ) :=
  ‖P t‖^2 / m (X t)

/-- The momentum equation is stated against every real direction,
which avoids choosing a second coordinate convention for gradients. -/
def solves (m : Plane → ℝ) (X P : ℝ → Plane) : Prop :=
  ∀ t : ℝ, HasDerivAt X ((2/m (X t)) • P t) t ∧
    ∃ v : Plane, HasDerivAt P v t ∧ ∀ w : Plane,
      inner ℝ w v = (‖P t‖^2 / (m (X t))^2) * fderiv ℝ m (X t) w

theorem monotone_scalar {f : ℝ → ℝ} (h : ∀ t, ∃ a : ℝ, HasDerivAt f a t ∧ 0 ≤ a) :
    Monotone f := by
  have hd : Differentiable ℝ f := fun t => by
    obtain ⟨a,ha,_⟩ := h t
    exact ha.differentiableAt
  apply monotone_of_deriv_nonneg hd
  intro t
  obtain ⟨a,ha,hp⟩ := h t
  rwa [ha.deriv]

theorem energy_derivative {m : Plane → ℝ} {X P : ℝ → Plane}
    (hm : Differentiable ℝ m) (hp : ∀ z, 0 < m z)
    (h : solves m X P) (t : ℝ) : HasDerivAt (energy m X P) 0 t := by
  obtain ⟨hx,v,hv,he⟩ := h t
  have hs : HasDerivAt (fun u => ‖P u‖^2) (2*inner ℝ (P t) v) t := by
    have d := hv.inner ℝ hv
    rw [real_inner_comm v (P t),← two_mul] at d
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm v (P t)] using d
  have hf := (hm (X t)).hasFDerivAt.comp_hasDerivAt t hx
  have hq := hs.div hf (hp (X t)).ne'
  have hn := (hp (X t)).ne'
  rw [map_smul,smul_eq_mul,he (P t)] at hq
  have e : (2*(‖P t‖^2 / (m (X t))^2 * fderiv ℝ m (X t) (P t)) * m (X t) -
      ‖P t‖^2 * (2/m (X t) * fderiv ℝ m (X t) (P t))) / (m (X t))^2 = 0 := by
    field_simp
    <;> ring
  simp only [Function.comp_apply, e] at hq
  exact hq

theorem energy_conserved {m : Plane → ℝ} {X P : ℝ → Plane}
    (hm : Differentiable ℝ m) (hp : ∀ z, 0 < m z)
    (h : solves m X P) (s t : ℝ) : energy m X P t = energy m X P s := by
  have hd := energy_derivative hm hp h
  have hg : Monotone (energy m X P) :=
    monotone_scalar (fun x => ⟨0,hd x,le_rfl⟩)
  have hk : Monotone (fun x => -(energy m X P x)) :=
    monotone_scalar (fun x => ⟨-0,(hd x).neg,by norm_num⟩)
  rcases le_total s t with hst | hts
  · exact le_antisymm (neg_le_neg_iff.mp (hk hst)) (hg hst)
  · exact le_antisymm (hg hts) (neg_le_neg_iff.mp (hk hts))

theorem momentum_square {m : Plane → ℝ} {X P : ℝ → Plane}
    (hm : Differentiable ℝ m) (hp : ∀ z, 0 < m z)
    (h : solves m X P) {s : ℝ} (hs : energy m X P s = 1) (t : ℝ) :
    ‖P t‖^2 = m (X t) := by
  have e := (energy_conserved hm hp h s t).trans hs
  exact (div_eq_one_iff_eq (hp _).ne').mp e

theorem virial_monotone {m : Plane → ℝ} {X P : ℝ → Plane}
    (hm : Differentiable ℝ m) (hp : ∀ z, 0 < m z)
    (hb : ∀ z, ‖fderiv ℝ m z‖ * ‖z‖ ≤ m z)
    (h : solves m X P) {s : ℝ} (hs : energy m X P s = 1) :
    Monotone (fun t => inner ℝ (X t) (P t) - t) := by
  apply monotone_scalar
  intro t
  obtain ⟨hx,v,hv,he⟩ := h t
  have hd := (hx.inner ℝ hv).sub (hasDerivAt_id' t)
  refine ⟨_,hd,?_⟩
  have hn := hp (X t)
  have ht := momentum_square hm hp h hs t
  have hq : |fderiv ℝ m (X t) (X t)| ≤ m (X t) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ m (X t)).le_opNorm (X t)).trans (hb _)
  have ha : -1 ≤ (‖P t‖^2 / m (X t)^2) * fderiv ℝ m (X t) (X t) := by
    have heq : ‖P t‖^2 / m (X t)^2 = 1 / m (X t) := by
      rw [ht]
      have hne := hn.ne'
      field_simp
    rw [heq,div_mul_eq_mul_div,one_mul,le_div_iff₀ hn]
    linarith [(abs_le.mp hq).1]
  have h₀ : inner ℝ ((2/m (X t)) • P t) (P t) = 2 := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,ht,div_mul_cancel₀ _ hn.ne']
  rw [h₀,he (X t)]
  linarith

/-- The time separation bound is uniform over the whole class. -/
theorem no_return {m : Plane → ℝ} {X P : ℝ → Plane} {R s t : ℝ}
    (hm : Differentiable ℝ m) (hp : ∀ z, 0 < m z) (hu : ∀ z, m z ≤ 2)
    (hb : ∀ z, ‖fderiv ℝ m z‖ * ‖z‖ ≤ m z)
    (h : solves m X P) (hs : energy m X P s = 1)
    (hx : ‖X s‖ ≤ R) (ht : 4*R < |t-s|) : R < ‖X t‖ := by
  by_contra! hy
  have hd := virial_monotone hm hp hb h hs
  have hval (u : ℝ) (hz : ‖X u‖ ≤ R) : |inner ℝ (X u) (P u)| ≤ 2*R := by
    have hq := (momentum_square hm hp h hs u).trans_le (hu (X u))
    have hk : ‖P u‖ ≤ 2 := by nlinarith
    rw [← Real.norm_eq_abs]
    apply (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    rw [mul_comm]
    exact mul_le_mul hk hz (norm_nonneg _) (by norm_num)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hval s hx)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hval t hy)
  apply (not_le.mpr ht)
  rw [abs_le]
  rcases le_total s t with hst | hts
  · have := hd hst
    constructor <;> linarith [norm_nonneg (X s)]
  · have := hd hts
    constructor <;> linarith [norm_nonneg (X s)]

#print axioms monotone_scalar
#print axioms energy_derivative
#print axioms energy_conserved
#print axioms momentum_square
#print axioms virial_monotone
#print axioms no_return
end Helmholtz.Concentration.Virial
end
