import TravelBounds

/-!
Appendix B.2, lines 2953–2989. Classification C.
The exact zero and first distance coefficients from TravelInput. No
CommonTransport, regularity of the minimizing family or derivative of
the infimum is passed as an argument.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

theorem first_variation {μ : MetricJet} {Φ : PhaseJet} {J : ℕ}
    (hJ : 1 ≤ J) (hc : finite_metric μ J) (hb : base_phase Φ) (hE : Eikonal μ Φ J)
    (hf : ContDiffOn ℝ (J+3 : ℕ) (fun w : Plane × ℝ => Φ 1 w.1 w.2) (U ×ˢ Set.univ))
    {z z' : Plane} (hz : z ∈ K) (hz' : z' ∈ K)
    {θ : ℝ} (he : ‖z'-z‖ • direction θ = z'-z) :
    diskDistance μ J z z' 0 = ‖z'-z‖ ∧
    HasDerivAt (diskDistance μ J z z') ((Φ 1 z' θ).re - (Φ 1 z θ).re) 0 ∧
    Φ 1 z' θ - Φ 1 z θ = (distanceCoeff (diskDistance μ J z z') 1 : ℂ) := by
  obtain ⟨hφ,hr,hi⟩ := phase_regular hf θ
  have ht := fun x hx => real_transport hJ hb hE hφ (x := x) hx
  have him := imag_endpoints hz hz' he hi (fun x hx => (ht x hx).2)
  obtain ⟨L,_,hL⟩ := distance_error hJ hc
    (fun x hx => base_metric hb hE (K_sub_U hx)) hr (direction_unit θ)
    (fun x hx => (ht x hx).1) hz hz' he
  obtain ⟨h₀,h₁⟩ := derivative_of_error hL
  refine ⟨h₀,h₁,?_⟩
  rw [distanceCoeff,iteratedDeriv_one,h₁.deriv]
  apply Complex.ext
  · simp [realPart]
  · simp [him]

theorem angular_base {Φ : PhaseJet} (hb : base_phase Φ)
    {z z' : Plane} (hz : z ∈ K) (hz' : z' ∈ K)
    {θ : ℝ} (he : ‖z'-z‖ • direction θ = z'-z) :
    (fun s : ℝ => Φ 0 z' s - Φ 0 z s) =
      fun s : ℝ => ((‖z'-z‖ * Real.cos (s-θ) : ℝ) : ℂ) := by
  funext s
  rw [hb _ (K_sub_U hz') s,hb _ (K_sub_U hz) s,← Complex.ofReal_sub,← inner_sub_left]
  apply congrArg Complex.ofReal
  calc
    _ = inner ℝ (‖z'-z‖ • direction θ) (direction s) := by rw [he]
    _ = _ := by
      rw [real_inner_smul_left,Real.cos_sub]
      simp [direction,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
      <;> ring

/-- The angular Hessian at the chord direction is minus the chord length.
There is no inverse-distance division in the distance comparison itself. -/
theorem angular_coefficients {Φ : PhaseJet} (hb : base_phase Φ)
    {z z' : Plane} (hz : z ∈ K) (hz' : z' ∈ K)
    {θ : ℝ} (he : ‖z'-z‖ • direction θ = z'-z) :
    let g := fun s : ℝ => Φ 0 z' s - Φ 0 z s
    g θ = (‖z'-z‖ : ℂ) ∧ iteratedDeriv 1 g θ = 0 ∧
      iteratedDeriv 2 g θ = -(‖z'-z‖ : ℂ) := by
  let d := ‖z'-z‖
  let g := fun s : ℝ => Φ 0 z' s - Φ 0 z s
  let k := fun s : ℝ => ((-d * Real.sin (s-θ) : ℝ) : ℂ)
  have hg : deriv g = k := by
    funext s
    have ha := (((hasDerivAt_id' s).sub_const θ).cos).const_mul d
    have hreal : HasDerivAt (fun t => d * Real.cos (t-θ)) (-d * Real.sin (s-θ)) s := by
      simpa [mul_neg,neg_mul] using ha
    have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hreal
    unfold g
    rw [angular_base hb hz hz' he]
    exact hcomplex.deriv
  have hk : deriv k θ = -(d : ℂ) := by
    have ha := (((hasDerivAt_id' θ).sub_const θ).sin).const_mul (-d)
    have hreal : HasDerivAt (fun t => -d * Real.sin (t-θ)) (-d) θ := by
      simpa using ha
    have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hreal
    simpa [k,Function.comp_def] using hcomplex.deriv
  change g θ = _ ∧ iteratedDeriv 1 g θ = _ ∧ iteratedDeriv 2 g θ = _
  refine ⟨?_,?_,?_⟩
  · have hbase := congrFun (angular_base hb hz hz' he) θ
    refine hbase.trans ?_
    simp
  · rw [iteratedDeriv_one,hg]
    simp [k]
  · change iteratedDeriv (1+1) g θ = _
    rw [iteratedDeriv_succ,iteratedDeriv_one,hg,hk]

theorem first_correction {J : ℕ} (hJ : 1 ≤ J) (a : ℕ → ℂ) :
    (correction J a).coeff 1 = a 1 := by
  induction J with
  | zero => omega
  | succ J ih =>
    cases J with
    | zero => simp [correction,Polynomial.coeff_C_mul]
    | succ k =>
      have he : correction (k+2) a = correction (k+1) a +
          Polynomial.C (a (k+2)) * Polynomial.X^(k+2) := by
        unfold correction
        rw [Finset.sum_range_succ _ (k+1)]
      rw [he,Polynomial.coeff_add,ih (by omega),Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      simp [show k+2 ≠ 1 by omega,show 1 ≠ k+2 by omega]

theorem substituted_zero (Φ : PhaseJet) (J : ℕ) (z z' : Plane) (θ : ℝ)
    (a : ℕ → ℂ) (d : ℕ) :
    substituted Φ J z z' θ a d 0 =
      iteratedDeriv d (fun t => Φ 0 z' t - Φ 0 z t) θ := by
  simp [substituted]

theorem substituted_one (Φ : PhaseJet) {J : ℕ} (hJ : 1 ≤ J) (z z' : Plane) (θ : ℝ)
    (a : ℕ → ℂ) (d : ℕ) :
    substituted Φ J z z' θ a d 1 =
      a 1 * iteratedDeriv (1+d) (fun t => Φ 0 z' t - Φ 0 z t) θ +
        iteratedDeriv d (fun t => Φ 1 z' t - Φ 1 z t) θ := by
  simp [substituted,Finset.sum_range_succ,first_correction hJ,
    Polynomial.coeff_one,Nat.factorial]

/-- The requested stationary equation and critical value at orders 0 and
1 in the original polynomial interface. The correction is constructed
after the endpoints and the incoming angle have been fixed. -/
theorem first_critical_value {μ : MetricJet} {Φ : PhaseJet} {J : ℕ}
    (hJ : 1 ≤ J) (hc : finite_metric μ J) (hb : base_phase Φ) (hE : Eikonal μ Φ J)
    (hf : ContDiffOn ℝ (J+3 : ℕ) (fun w : Plane × ℝ => Φ 1 w.1 w.2) (U ×ˢ Set.univ))
    {z z' : Plane} (hz : z ∈ K) (hz' : z' ∈ K) (hne : z ≠ z')
    {θ : ℝ} (he : ‖z'-z‖ • direction θ = z'-z) :
    ∃ a : ℕ → ℂ, (∀ j ≤ 1, substituted Φ J z z' θ a 1 j = 0) ∧
      ∀ j ≤ 1, substituted Φ J z z' θ a 0 j =
        (distanceCoeff (diskDistance μ J z z') j : ℂ) := by
  obtain ⟨h₀,_,h₁⟩ := first_variation hJ hc hb hE hf hz hz' he
  obtain ⟨hc₀,hc₁,hc₂⟩ := angular_coefficients hb hz hz' he
  let v := iteratedDeriv 1 (fun t => Φ 1 z' t - Φ 1 z t) θ
  let a := fun _ : ℕ => v / (‖z'-z‖ : ℂ)
  have hd : (‖z'-z‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  refine ⟨a,?_,?_⟩
  · intro j hj
    interval_cases j
    · rw [substituted_zero,hc₁]
    · rw [substituted_one Φ hJ,hc₂]
      change v / (‖z'-z‖ : ℂ) * -(‖z'-z‖ : ℂ) + v = 0
      rw [mul_neg,div_mul_cancel₀ _ hd,neg_add_cancel]
  · intro j hj
    interval_cases j
    · change Φ 0 z' θ - Φ 0 z θ = _ at hc₀
      rw [substituted_zero,iteratedDeriv_zero,hc₀,distanceCoeff,iteratedDeriv_zero,h₀]
      simp
    · rw [substituted_one Φ hJ,hc₁,iteratedDeriv_zero,mul_zero,zero_add,h₁]

/-- Input quantifiers of B.2, with no new restrictions on h, c₀ or the
endpoints. The derivative statement is at zero. Neighborhood C^J regularity
and all orders above one remain separate obligations. -/
theorem travel_input_leading {J : ℕ} {m : ℝ} {μ : ℝ → MetricJet} {Φ : ℝ → PhaseJet}
    (hin : TravelInput J m μ Φ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀, ∀ z ∈ K, ∀ z' ∈ K, z ≠ z' →
      ∀ θ : ℝ, ‖z'-z‖ • direction θ = z'-z →
        HasDerivAt (diskDistance (μ h) J z z') (((Φ h) 1 z' θ).re - ((Φ h) 1 z θ).re) 0 ∧
        ∃ a : ℕ → ℂ, (∀ j ≤ 1, substituted (Φ h) J z z' θ a 1 j = 0) ∧
          ∀ j ≤ 1, substituted (Φ h) J z z' θ a 0 j =
            (distanceCoeff (diskDistance (μ h) J z z') j : ℂ) := by
  obtain ⟨hJ,_,_,h₀,_,hh₀,hall⟩ := hin
  refine ⟨h₀,hh₀,?_⟩
  intro h hh z hz z' hz' hne θ he
  obtain ⟨hreg,hbase,hE,_⟩ := hall h hh
  have hc : finite_metric (μ h) J := fun j hj =>
    (hreg j hj).1.continuousOn.mono K_sub_U
  have hf := (hreg 1 hJ).2.1
  exact ⟨(first_variation hJ hc hbase hE hf hz hz' he).2.1,
    first_critical_value hJ hc hbase hE hf hz hz' hne he⟩

#print axioms first_variation
#print axioms angular_base
#print axioms angular_coefficients
#print axioms first_correction
#print axioms substituted_zero
#print axioms substituted_one
#print axioms first_critical_value
#print axioms travel_input_leading
end Helmholtz.Concentration.BTwo
end
