import TravelPaths

/-!
Appendix B.2, lines 2953–2989. Order zero and one in the complex
eikonal equation. Classification C. The first phase is not assumed real.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo
open Set MeasureTheory Metric
open scoped Topology ContDiff

def grad (p : Plane → ℝ) (x : Plane) : Plane :=
  !₂[fderiv ℝ p x (basisVec 0),fderiv ℝ p x (basisVec 1)]

theorem basis_expand (v : Plane) :
    v 0 • basisVec 0 + v 1 • basisVec 1 = v := by
  ext j
  fin_cases j <;> simp [basisVec]

theorem inner_basis (v : Plane) (j : Fin 2) :
    inner ℝ v (basisVec j) = v j := by
  fin_cases j <;> simp [basisVec,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]

theorem grad_eval (p : Plane → ℝ) (x v : Plane) :
    inner ℝ (grad p x) v = fderiv ℝ p x v := by
  have h := congrArg (fderiv ℝ p x) (basis_expand v)
  simpa [grad,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,smul_eq_mul,mul_comm] using h

theorem regular.grad_cont {p : Plane → ℝ} (hp : regular p) :
    ContinuousOn (grad p) K := by
  have hc (j : Fin 2) : ContinuousOn (fun y => grad p y j) K := by
    have h : ContinuousOn (fun y => fderiv ℝ p y (basisVec j)) K :=
      hp.2.clm_apply continuousOn_const
    fin_cases j <;> simpa [grad] using h
  have he : grad p = fun y => grad p y 0 • basisVec 0 + grad p y 1 • basisVec 1 :=
    funext fun y => (basis_expand (grad p y)).symm
  rw [he]
  exact ((hc 0).smul continuousOn_const).add ((hc 1).smul continuousOn_const)

theorem eval_two (L : Plane →L[ℝ] ℂ) (v : Plane) :
    L v = (v 0 : ℂ) * L (basisVec 0) + (v 1 : ℂ) * L (basisVec 1) := by
  simpa only [map_add,map_smul,Complex.real_smul] using
    (congrArg L (basis_expand v)).symm

theorem direction_unit (θ : ℝ) : ‖direction θ‖ = 1 := by
  have h₀ : inner ℝ (direction θ) (direction θ) = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simpa [direction, Real.inner_apply, sq, add_comm] using Real.sin_sq_add_cos_sq θ
  rw [real_inner_self_eq_norm_sq] at h₀
  nlinarith [norm_nonneg (direction θ)]

def base_phase (Φ : PhaseJet) : Prop :=
  ∀ z ∈ U, ∀ θ : ℝ, Φ 0 z θ = (inner ℝ z (direction θ) : ℂ)

theorem base_phase.deriv_basis {Φ : PhaseJet} (hb : base_phase Φ) {x : Plane}
    (hx : x ∈ U) (θ : ℝ) (j : Fin 2) :
    fderiv ℝ (fun w => Φ 0 w θ) x (basisVec j) = (direction θ j : ℂ) := by
  let L := Complex.ofRealCLM.comp (innerSL ℝ (direction θ))
  have hd : HasFDerivAt (fun w => Φ 0 w θ) L x := by
    apply L.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    change Φ 0 y θ = (inner ℝ (direction θ) y : ℂ)
    rw [hb y hy θ,real_inner_comm]
  rw [hd.fderiv]
  change (inner ℝ (direction θ) (basisVec j) : ℂ) = _
  rw [inner_basis]

/-- The constant metric coefficient follows from the angular phase at
order zero. It is not an extra flatness hypothesis. -/
theorem base_metric {μ : MetricJet} {Φ : PhaseJet} {J : ℕ}
    (hb : base_phase Φ) (hE : Eikonal μ Φ J) {x : Plane} (hx : x ∈ U) :
    μ 0 x = 1 := by
  have h := hE 0 (Nat.zero_le J) x hx 0
  have hu : (μ 0 x : ℂ) = 1 := by
    simpa [Finset.sum_range_succ,Fin.sum_univ_two,hb.deriv_basis hx,direction] using h.symm
  exact_mod_cast hu

/-- Order one, including both terms of the convolution. -/
theorem transport {μ : MetricJet} {Φ : PhaseJet} {J : ℕ} (hJ : 1 ≤ J)
    (hb : base_phase Φ) (hE : Eikonal μ Φ J) {x : Plane} (hx : x ∈ U) (θ : ℝ) :
    2 * fderiv ℝ (fun w => Φ 1 w θ) x (direction θ) = (μ 1 x : ℂ) := by
  have h := hE 1 hJ x hx θ
  simp [Finset.sum_range_succ,Fin.sum_univ_two,hb.deriv_basis hx] at h
  rw [eval_two,← h]
  ring

def realPart (Φ : PhaseJet) (θ : ℝ) (x : Plane) := (Φ 1 x θ).re
def imaginary (Φ : PhaseJet) (θ : ℝ) (x : Plane) := (Φ 1 x θ).im

theorem regular_of_C1 {p : Plane → ℝ} (hp : ContDiffOn ℝ 1 p U) : regular p := by
  constructor
  · intro x hx
    have hu := K_sub_U hx
    exact (hp.differentiableOn one_ne_zero x hu).differentiableAt (isOpen_ball.mem_nhds hu)
  · have hh := hp.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl
    refine (hh.mono K_sub_U).congr ?_
    intro x hx
    exact (fderivWithin_of_isOpen isOpen_ball (K_sub_U hx)).symm

theorem phase_regular {Φ : PhaseJet} {J : ℕ}
    (hf : ContDiffOn ℝ (J+3 : ℕ) (fun w : Plane × ℝ => Φ 1 w.1 w.2) (U ×ˢ Set.univ))
    (θ : ℝ) :
    ContDiffOn ℝ 1 (fun x => Φ 1 x θ) U ∧
    regular (realPart Φ θ) ∧ regular (imaginary Φ θ) := by
  have h : ContDiffOn ℝ 1 (fun x => Φ 1 x θ) U := by
    have h₁ : (1 : ℕ) ≤ J + 3 := by omega
    have hj : ContDiffOn ℝ 1 (fun w : Plane × ℝ => Φ 1 w.1 w.2) (U ×ˢ Set.univ) :=
      hf.of_le (by exact_mod_cast h₁)
    exact hj.comp ((contDiff_id.prodMk contDiff_const).contDiffOn)
      (fun x hx => ⟨hx,mem_univ _⟩)
  refine ⟨h,regular_of_C1 ?_,regular_of_C1 ?_⟩
  · exact Complex.reCLM.contDiff.contDiffOn.comp h (mapsTo_univ _ _)
  · exact Complex.imCLM.contDiff.contDiffOn.comp h (mapsTo_univ _ _)

theorem real_transport {μ : MetricJet} {Φ : PhaseJet} {J : ℕ} (hJ : 1 ≤ J)
    (hb : base_phase Φ) (hE : Eikonal μ Φ J) {θ : ℝ}
    (hf : ContDiffOn ℝ 1 (fun x => Φ 1 x θ) U) {x : Plane} (hx : x ∈ K) :
    2 * fderiv ℝ (realPart Φ θ) x (direction θ) = μ 1 x ∧
    fderiv ℝ (imaginary Φ θ) x (direction θ) = 0 := by
  have hu := K_sub_U hx
  have hd := (hf.differentiableOn one_ne_zero x hu).differentiableAt (isOpen_ball.mem_nhds hu)
  have he := transport hJ hb hE hu θ
  constructor
  · have hr := Complex.reCLM.hasFDerivAt.comp x hd.hasFDerivAt
    change 2 * fderiv ℝ (Complex.reCLM ∘ fun w => Φ 1 w θ) x (direction θ) = _
    rw [hr.fderiv]
    change 2 * (fderiv ℝ (fun w => Φ 1 w θ) x (direction θ)).re = _
    simpa [Complex.mul_re] using congrArg Complex.re he
  · have hi := Complex.imCLM.hasFDerivAt.comp x hd.hasFDerivAt
    change fderiv ℝ (Complex.imCLM ∘ fun w => Φ 1 w θ) x (direction θ) = _
    rw [hi.fderiv]
    change (fderiv ℝ (fun w => Φ 1 w θ) x (direction θ)).im = 0
    have h := congrArg Complex.im he
    simp [Complex.mul_im] at h
    simpa using h

/-- Even for complex-valued phases, the first endpoint difference is real.
The imaginary transport equation is integrated along the original chord. -/
theorem imag_endpoints {z z' : Plane} (hz : z ∈ K) (hz' : z' ∈ K)
    {θ : ℝ} (he : ‖z'-z‖ • direction θ = z'-z) {Φ : PhaseJet}
    (hp : regular (imaginary Φ θ))
    (hv : ∀ x ∈ K, fderiv ℝ (imaginary Φ θ) x (direction θ) = 0) :
    (Φ 1 z' θ).im = (Φ 1 z θ).im := by
  have hc := chord_path hz hz'
  have hu := hc.integrate_flux hp 0 1
  have hz₀ : (∫ t in (0:ℝ)..1, traceFlux (imaginary Φ θ) 0 1 (chord z z') t) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
        refine intervalIntegral.integral_congr ?_
        intro t ht
        have ht' : t ∈ seg := by simpa only [uIcc_of_le zero_le_one] using ht
        rw [traceFlux,flux,chord_velocity z z' ht',← he,map_smul,
          hv _ (hc.2.2.2 ht')]
        simp
      _ = 0 := by simp
  rw [hz₀,inner_zero_left,zero_add,one_mul] at hu
  exact sub_eq_zero.mp hu.symm

#print axioms basis_expand
#print axioms inner_basis
#print axioms grad_eval
#print axioms regular.grad_cont
#print axioms eval_two
#print axioms direction_unit
#print axioms base_phase.deriv_basis
#print axioms base_metric
#print axioms transport
#print axioms regular_of_C1
#print axioms phase_regular
#print axioms real_transport
#print axioms imag_endpoints
end Helmholtz.Concentration.BTwo
end
