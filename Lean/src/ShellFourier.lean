import ShellPhysical

/-!
Proposition 4.1, Lemma 4.8. Identification of the operator kernel
without an unjustified Fubini argument for general L² input functions.
The only inversion used is for a single vector with integrable spectrum.
We expose this basic Fourier API separately from the application.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open Set MeasureTheory
open scoped ComplexConjugate ContDiff

def posPhase (x ξ : Plane) : ℂ :=
  Complex.exp (((2*Real.pi*inner ℝ x ξ : ℝ) : ℂ) * Complex.I)

def inverseIntegral (m : Plane → ℂ) (x : Plane) :=
  ∫ ξ, posPhase x ξ * m ξ

def rowSymbol (m : Plane → ℂ) (x ξ : Plane) :=
  conj (posPhase x ξ * m ξ)

def InverseL1 (Φ : Frame) : Prop :=
  ∀ u : Signal, Integrable (fun ξ => Φ u ξ) →
    ∀ᵐ x ∂(volume : Measure Plane), u x = inverseIntegral (fun ξ => Φ u ξ) x

theorem phase_sub (x y ξ : Plane) :
    posPhase x ξ * conj (posPhase y ξ) = posPhase (x-y) ξ := by
  unfold posPhase
  rw [← Complex.exp_conj,← Complex.exp_add,inner_sub_left]
  apply congrArg Complex.exp
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,
    Complex.ofReal_sub]
  ring

theorem phase_scale (h : ℝ) (x ξ : Plane) :
    posPhase (h • x) ξ = posPhase x (h • ξ) := by
  simp only [posPhase,real_inner_smul_left,real_inner_smul_right]

theorem phase_cont (x : Plane) : Continuous (posPhase x) := by
  unfold posPhase
  fun_prop

theorem row_inverse (m : Plane → ℂ) (x y : Plane) :
    conj (inverseIntegral (rowSymbol m x) y) = inverseIntegral m (x-y) := by
  unfold inverseIntegral
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro ξ
  simp only [rowSymbol,map_mul,starRingEnd_self_apply,← phase_sub]
  ring

theorem row_compact {m : Plane → ℂ} (hk : HasCompactSupport m) (x : Plane) :
    HasCompactSupport (rowSymbol m x) := by
  have hsub : tsupport (rowSymbol m x) ⊆ tsupport m := by
    apply closure_mono
    intro ξ hξ
    change rowSymbol m x ξ ≠ 0 at hξ
    change m ξ ≠ 0
    intro h
    exact hξ (by simp [rowSymbol,h])
  exact (show IsCompact (tsupport m) from hk).of_isClosed_subset isClosed_closure hsub

theorem row_vector {m : Plane → ℂ} (hm : Continuous m) (hk : HasCompactSupport m)
    (x : Plane) :
    ∃ v : Signal, Integrable (fun ξ => v ξ) ∧
      (fun ξ => v ξ) =ᵐ[volume] rowSymbol m x := by
  have hc : Continuous (rowSymbol m x) := Complex.continuous_conj.comp ((phase_cont x).mul hm)
  have hs := row_compact hk x
  have hi : Integrable (rowSymbol m x) volume := hc.integrable_of_hasCompactSupport hs
  have hl : MemLp (rowSymbol m x) 2 (volume : Measure Plane) := by
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    have hsq : HasCompactSupport (fun ξ => ‖rowSymbol m x ξ‖^2) := by
      refine (show IsCompact (tsupport (rowSymbol m x)) from hs).of_isClosed_subset
        isClosed_closure (closure_mono ?_)
      intro ξ hξ
      change ‖rowSymbol m x ξ‖^2 ≠ 0 at hξ
      exact fun h => hξ (by simp [h])
    exact (hc.norm.pow 2).integrable_of_hasCompactSupport hsq
  exact ⟨hl.toLp _,hi.congr hl.coeFn_toLp.symm,hl.coeFn_toLp⟩

theorem inverse_congr {p q : Plane → ℂ} (h : p =ᵐ[volume] q) (x : Plane) :
    inverseIntegral p x = inverseIntegral q x := by
  refine integral_congr_ae ?_
  filter_upwards [h] with ξ he
  rw [he]


/-- The compact spectrum makes the product with an arbitrary L²
Fourier transform integrable. This justification is needed before
using pointwise Fourier inversion. -/
theorem compact_product {m : Plane → ℂ} (hm : Continuous m)
    (hk : HasCompactSupport m) (f : Signal) :
    Integrable (fun ξ => m ξ * f ξ) := by
  obtain ⟨v,_,hv⟩ := row_vector hm hk 0
  refine (L2.integrable_inner (𝕜 := ℂ) v f).congr ?_
  filter_upwards [hv] with ξ he
  change f ξ * conj (v ξ) = _
  rw [he]
  simp [rowSymbol,posPhase,mul_comm]

/-- Plancherel duality applied separately at each output point.
There is no evaluation of an arbitrary L² input at a fixed point
and no interchange of two non-absolutely convergent integrals. -/
theorem inverse_row_pair {Φ : Frame} (hinv : InverseL1 Φ)
    {m : Plane → ℂ} (hm : Continuous m) (hk : HasCompactSupport m)
    (f : Signal) (x : Plane) :
    Integrable (fun y => inverseIntegral m (x-y) * f y) ∧
    inverseIntegral (fun ξ => m ξ * Φ f ξ) x = ∫ y, inverseIntegral m (x-y) * f y := by
  obtain ⟨v,hi,hv⟩ := row_vector hm hk x
  let u := Φ.symm v
  have hΦ : Φ u = v := Φ.apply_symm_apply v
  have hi' : Integrable (fun ξ => Φ u ξ) := by rw [hΦ]; exact hi
  have hu : ∀ᵐ y ∂(volume : Measure Plane), conj (u y) = inverseIntegral m (x-y) := by
    filter_upwards [hinv u hi'] with y hy
    rw [hy,hΦ,inverse_congr hv,row_inverse]
  have hphys : (fun y => inner ℂ (u y) (f y)) =ᵐ[volume]
      fun y => inverseIntegral m (x-y) * f y := by
    filter_upwards [hu] with y hy
    change f y * conj (u y) = _
    rw [hy,mul_comm]
  have hspec : (fun ξ => inner ℂ (v ξ) (Φ f ξ)) =ᵐ[volume]
      fun ξ => posPhase x ξ * (m ξ * Φ f ξ) := by
    filter_upwards [hv] with ξ hξ
    change Φ f ξ * conj (v ξ) = _
    rw [hξ]
    simp only [rowSymbol,starRingEnd_self_apply]
    ring
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) u f).congr hphys,?_⟩
  calc
    _ = inner ℂ v (Φ f) := by rw [L2.inner_def]; exact integral_congr_ae hspec.symm
    _ = inner ℂ u f := by rw [← hΦ,Φ.inner_map_map]
    _ = _ := by rw [L2.inner_def]; exact integral_congr_ae hphys

theorem multiplier_kernel {Φ : Frame} (hinv : InverseL1 Φ)
    {m : Plane → ℂ} (hm : Continuous m) (hk : HasCompactSupport m)
    {A : L2Op} (ha : ∀ f : Signal, ∀ᵐ ξ ∂(volume : Measure Plane),
      Φ (A f) ξ = m ξ * Φ f ξ) :
    integralRep A (fun x y => inverseIntegral m (x-y)) := by
  intro f
  have hi : Integrable (fun ξ => Φ (A f) ξ) :=
    (compact_product hm hk (Φ f)).congr (Filter.EventuallyEq.symm (ha f))
  filter_upwards [hinv (A f) hi] with x hx
  obtain ⟨hint,he⟩ := inverse_row_pair hinv hm hk f x
  exact ⟨hint,hx.trans ((inverse_congr (ha f) x).trans he)⟩

theorem scaled_compact {m : Plane → ℂ} (hk : HasCompactSupport m)
    {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (fun ξ => m (scaled h ξ)) := by
  let a := 2*Real.pi*h
  have hp : 0 < a := by unfold a; positivity
  let r := fun ξ : Plane => a⁻¹ • ξ
  have hr : Continuous r := by unfold r; fun_prop
  have hc := (show IsCompact (tsupport m) from hk).image hr
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  intro ξ hξ
  change m (scaled h ξ) ≠ 0 at hξ
  refine ⟨scaled h ξ,subset_closure hξ,?_⟩
  change a⁻¹ • (a • ξ) = ξ
  rw [inv_smul_smul₀ hp.ne']


def planeProfile (m : Plane → ℂ) : Plane → ℂ :=
  inverseIntegral (fun ξ => m (scaled 1 ξ))

/-- Haar scaling in the plane. This formulation makes the dimensional
constant explicit and independent of the Fourier normalization. -/
def PlaneDilation : Prop :=
  ∀ (h : ℝ), 0 < h → ∀ u : Plane → ℂ,
    (∫ ξ : Plane, u (h • ξ)) = ((h^2 : ℝ) : ℂ)⁻¹ * ∫ ξ, u ξ

theorem inverse_scale (dilate : PlaneDilation)
    (m : Plane → ℂ) {h : ℝ} (hh : 0 < h) (x y : Plane) :
    inverseIntegral (fun ξ => m (scaled h ξ)) (x-y) =
      convolutionKernel (planeProfile m) h x y := by
  let g := fun ξ => posPhase (h⁻¹ • (x-y)) ξ * m (scaled 1 ξ)
  have he (ξ : Plane) : g (h • ξ) = posPhase (x-y) ξ * m (scaled h ξ) := by
    have hξ : scaled 1 (h • ξ) = scaled h ξ := by
      unfold scaled
      rw [smul_smul,mul_one]
    have hp : posPhase (h⁻¹ • (x-y)) (h • ξ) = posPhase (x-y) ξ := by
      rw [← phase_scale,smul_inv_smul₀ hh.ne']
    unfold g
    rw [hp,hξ]
  refine Eq.trans ?_ (dilate h hh g)
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => (he ξ).symm)

theorem scaled_representation {Φ : Frame} (hinv : InverseL1 Φ)
    (dilate : PlaneDilation) {m : Plane → ℂ} (hm : Continuous m)
    (hk : HasCompactSupport m) {D : ℝ → L2Op} (hd : Acts Φ D m)
    {h : ℝ} (hh : 0 < h) :
    integralRep (D h) (convolutionKernel (planeProfile m) h) := by
  have hc : Continuous (scaled h) := by unfold scaled; fun_prop
  have he := multiplier_kernel hinv (hm.comp hc) (scaled_compact hk hh) (hd h hh)
  have hfun : (fun x y => inverseIntegral (m ∘ scaled h) (x-y)) =
      convolutionKernel (planeProfile m) h := funext fun x =>
    funext fun y => inverse_scale dilate m hh x y
  rw [← hfun]
  exact he

#print axioms phase_sub
#print axioms phase_scale
#print axioms phase_cont
#print axioms row_inverse
#print axioms row_compact
#print axioms row_vector
#print axioms inverse_congr
#print axioms compact_product
#print axioms inverse_row_pair
#print axioms multiplier_kernel
#print axioms scaled_compact
#print axioms inverse_scale
#print axioms scaled_representation

end Helmholtz.Nontrapping.EscapeGraph
end
