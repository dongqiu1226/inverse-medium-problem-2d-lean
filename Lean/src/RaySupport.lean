import RayMultipliers

/-!
Lemma 5.5, lines 1667–1678. Classification C.
Support is passed to an L² representative only after proving the spectral
regularity gain. The remaining density assertion concerns ordinary
Euclidean test functions, independently of the metric and ray data.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data MeasureTheory Set Filter FourierTransform Metric
open scoped Topology

def exteriorTests : Set State :=
  {k | ∀ v : Contrast, Supported v → inner ℝ (freq v) k = 0}

/-- Density of the H¹ tests in the real annihilator of supported functions.
It includes arbitrary imaginary physical tests. -/
def ExteriorDensity : Prop :=
  exteriorTests ⊆ closure (exteriorTests ∩ Set.range low.op)

theorem real_plancherel (f g : State) :
    inner ℝ (𝓕 f) (𝓕 g) = inner ℝ f g := by
  have h := norm_add_sq_real (𝓕 f) (𝓕 g)
  rw [← FourierTransform.fourier_add,Lp.norm_fourier_eq,Lp.norm_fourier_eq,Lp.norm_fourier_eq] at h
  linarith only [h,norm_add_sq_real f g]

theorem real_complex_pair (a : ℝ) (b : ℂ) :
    inner ℝ (a : ℂ) b = a * b.re := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  simp [mul_comm]

/-- Projection to real supported L² functions by inverse Fourier transform,
real part and the actual indicator of the unit disk. -/
theorem physical_projection (w : State) :
    ∃ v : Contrast, Supported v ∧ w - freq v ∈ exteriorTests := by
  let g : State := 𝓕⁻ w
  let a : Contrast := Complex.reCLM.compLp g
  let D := ball (0:Plane) 1
  have hD : MeasurableSet D := measurableSet_ball
  have hm := (Lp.memLp a).indicator hD
  let v := hm.toLp _
  have hv : ⇑v =ᵐ[volume] D.indicator ⇑a := hm.coeFn_toLp
  refine ⟨v,?_,?_⟩
  · filter_upwards [hv] with x hx
    intro h
    have hout : x ∉ D := by simpa [D,mem_ball] using h
    exact hx.trans (indicator_of_notMem hout _)
  · intro u hu
    have he : w = 𝓕 g := (fourier_fourierInv_eq w).symm
    rw [inner_sub_right,sub_eq_zero,he]
    unfold freq
    rw [real_plancherel,real_plancherel,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu,hv,Complex.ofRealCLM.coeFn_compLp u,Complex.ofRealCLM.coeFn_compLp v,
      Complex.reCLM.coeFn_compLp g] with x hx hV hu' hv' hr
    change a x = (g x).re at hr
    change (Complex.ofRealCLM.compLp u : State) x = (u x : ℂ) at hu'
    change (Complex.ofRealCLM.compLp v : State) x = (v x : ℂ) at hv'
    rw [hu',hv',real_complex_pair,real_complex_pair]
    by_cases hi : x ∈ D
    · rw [hV,indicator_of_mem hi,hr,Complex.ofReal_re]
    · have hout : 1 ≤ ‖x‖ := by simpa [D,mem_ball] using hi
      simp [hx hout]

/-- A continuous homogeneous identity valid for supported L² samples
passes to the closure of their normalized H⁻¹ coordinates. -/
theorem pass_identity (G H : State → ℝ)
    (hg : Continuous G) (hh : Continuous H)
    (gs : ∀ (c : ℝ) v, G (c • v) = c * G v)
    (hs : ∀ (c : ℝ) v, H (c • v) = c * H v)
    (he : ∀ v : Contrast, Supported v → G (down v) = H (down v))
    {z : State} (hz : z ∈ Limits) : G z = H z := by
  have hi : Limits ⊆ {v | G v = H v} := by
    apply closure_minimal _ (isClosed_eq hg hh)
    rintro _ ⟨v,hv,_,rfl⟩
    change G (unit v) = H (unit v)
    rw [unit,gs,hs,he v hv]
  exact hi hz

theorem exterior_vanish {z : State} (hz : z ∈ Limits) {k : State}
    (hk : low.op k ∈ exteriorTests) : inner ℝ z k = 0 := by
  exact pass_identity (fun u => inner ℝ u k) (fun _ => 0)
    (continuous_id.inner continuous_const) continuous_const
    (fun c v => real_inner_smul_left _ _ _) (fun _ _ => (mul_zero _).symm)
    (fun v hv => by rw [← low_freq,Factor.symm]; exact hk v hv) hz

theorem support_recovery (hd : ExteriorDensity) {w : State} (hz : low.op w ∈ Limits) :
    ∃ v : Contrast, Supported v ∧ freq v = w := by
  have hclosed : IsClosed {k : State | inner ℝ w k = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hr : exteriorTests ⊆ {k : State | inner ℝ w k = 0} := by
    refine hd.trans (closure_minimal ?_ hclosed)
    rintro _ ⟨hk, t, rfl⟩
    change inner ℝ w (low.op t) = 0
    rw [← low.symm]
    exact exterior_vanish hz hk
  obtain ⟨v,hv,he⟩ := physical_projection w
  have h₁ : inner ℝ w (w-freq v) = 0 := hr he
  have h₂ : inner ℝ (freq v) (w-freq v) = 0 := he v hv
  have h₃ : w - freq v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,h₁,h₂,sub_self]
  exact ⟨v,hv,(sub_eq_zero.mp h₃).symm⟩

#print axioms real_plancherel
#print axioms real_complex_pair
#print axioms physical_projection
#print axioms pass_identity
#print axioms exterior_vanish
#print axioms support_recovery
end Helmholtz.Interfaces.RayCompactness
end
