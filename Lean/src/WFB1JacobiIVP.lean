import WFB1JacobiSolve

/-!
Class C, Lemmas 5.2 and 5.5, source/main.tex 1478–1514 and 1640–1659.
Identify the constructed integral solution with the classical Jacobi field.
The affine rescaling of time is included, so the frequency of the equation
is d² times the curvature, with d the optical distance.
-/
noncomputable section
namespace Helmholtz.WFB1.Jacobi
open MeasureTheory Set
open scoped unitInterval
set_option maxHeartbeats 1200000

theorem kern_interval (t : I) (g : ℝ → ℝ) :
    (∫ s : I, kern t s * g s) = ∫ s in (0:ℝ)..(t:ℝ), ((t:ℝ)-s) * g s := by
  let f := fun s : ℝ ↦ max ((t:ℝ)-s) 0 * g s
  have he : (∫ s : I, kern t s * g s) = ∫ s in Icc (0:ℝ) 1, f s :=
    integral_subtype measurableSet_Icc f
  have hz : ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 1), s ∉ Icc (0:ℝ) (t:ℝ) → f s = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    intro hn
    have hst : (t:ℝ) < s := lt_of_not_ge (fun h ↦ hn ⟨hs.1,h⟩)
    simp [f, max_eq_right (sub_nonpos.mpr hst.le)]
  have hsub : Icc (0:ℝ) (t:ℝ) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right t.property.2
  rw [he, ← setIntegral_eq_integral_of_ae_compl_eq_zero hz,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub,
    intervalIntegral.integral_of_le t.property.1, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  exact congrArg (fun c : ℝ ↦ c * g s) (max_eq_left (sub_nonneg.mpr hs.2))

variable {u v f : ℝ → ℝ}

theorem normalized_ivp (hf : ContinuousOn f I)
    (hu : ∀ s ∈ I, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ I, HasDerivAt v (-(f s * u s)) s)
    (hu₀ : u 0 = 0) (hv₀ : v 0 = 1) (t : I) :
    u t = (t:ℝ) - ∫ s : I, kern t s * (f s * u s) := by
  let H := fun s : ℝ ↦ u s + ((t:ℝ)-s) * v s
  let g := fun s : ℝ ↦ ((t:ℝ)-s) * (f s * u s)
  have hs : uIcc (0:ℝ) (t:ℝ) ⊆ I := by
    rw [uIcc_of_le t.property.1]
    exact Icc_subset_Icc_right t.property.2
  have hd (s : ℝ) (h : s ∈ uIcc (0:ℝ) (t:ℝ)) : HasDerivAt H (-g s) s := by
    convert! (hu s (hs h)).add (((hasDerivAt_id' s).const_sub (t:ℝ)).mul (hv s (hs h))) using 1
    unfold g
    ring
  have hc : ContinuousOn u I := fun s h ↦ (hu s h).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable g volume 0 t :=
    ((continuousOn_const.sub continuousOn_id).mul ((hf.mono hs).mul (hc.mono hs))).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.neg
  rw [intervalIntegral.integral_neg] at he
  simp only [H,hu₀,hv₀,sub_self,zero_mul,add_zero,sub_zero,mul_one,zero_add] at he
  rw [kern_interval t (fun s ↦ f s * u s)]
  change u t = (t:ℝ) - ∫ s in (0:ℝ)..(t:ℝ), g s
  linarith

theorem identify_solution {F : Path} (h : IsUnit (system F))
    (hf : ContinuousOn f I) (he : ∀ t : I, F t = f t)
    (hu : ∀ s ∈ I, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ I, HasDerivAt v (-(f s * u s)) s)
    (hu₀ : u 0 = 0) (hv₀ : v 0 = 1) (t : I) : u t = solve F t := by
  have hc : ContinuousOn u I := fun s hs ↦ (hu s hs).continuousAt.continuousWithinAt
  let Y : Path := ⟨fun s ↦ u s, continuousOn_iff_continuous_domRestrict.mp hc⟩
  have hy : Y = solve F := by
    apply integral_unique h
    intro s
    simp_rw [he]
    exact normalized_ivp hf hu hv hu₀ hv₀ s
  exact congrArg (fun z : Path ↦ z t) hy

theorem physical_jacobi {d : ℝ} (hd : 0 < d) {K j p : ℝ → ℝ}
    (hk : ContinuousOn K (Icc 0 d)) (hj : ∀ s ∈ Icc 0 d, HasDerivAt j (p s) s)
    (hp : ∀ s ∈ Icc 0 d, HasDerivAt p (-(K s * j s)) s)
    (hj₀ : j 0 = 0) (hp₀ : p 0 = 1) {F : Path} (h : IsUnit (system F))
    (he : ∀ t : I, F t = d^2 * K (d * t)) (t : I) :
    j (d * t) / d = solve F t := by
  let φ := fun s : ℝ ↦ d * s
  have hφ : MapsTo φ I (Icc 0 d) := fun _ hs ↦
    ⟨mul_nonneg hd.le hs.1,mul_le_of_le_one_right hd.le hs.2⟩
  have hφ' (s : ℝ) : HasDerivAt φ d s := by
    simpa using (hasDerivAt_id' s).const_mul d
  refine identify_solution (u:=fun s ↦ j (d*s)/d) (v:=fun s ↦ p (d*s))
    (f:=fun s ↦ d^2 * K (d*s)) h
    (continuousOn_const.mul (hk.comp (by unfold φ; fun_prop) hφ)) he ?_ ?_
    (by simp [hj₀]) (by simp [hp₀]) t
  · intro s hs
    convert! ((hj _ (hφ hs)).comp s (hφ' s)).div_const d using 1
    unfold φ
    field_simp
  · intro s hs
    convert! (hp _ (hφ hs)).comp s (hφ' s) using 1
    unfold φ
    field_simp

/-- Symmetry of the endpoint density. A reversal of the same ray
reverses its curvature profile, with no sign change in the curvature. -/
theorem reverse_endpoint {d : ℝ} (hd : 0 ≤ d) {K L j p k q : ℝ → ℝ}
    (hrev : ∀ s ∈ Icc 0 d, L (d-s) = K s)
    (hj : ∀ s ∈ Icc 0 d, HasDerivAt j (p s) s)
    (hp : ∀ s ∈ Icc 0 d, HasDerivAt p (-(K s * j s)) s)
    (hk : ∀ s ∈ Icc 0 d, HasDerivAt k (q s) s)
    (hq : ∀ s ∈ Icc 0 d, HasDerivAt q (-(L s * k s)) s)
    (hj₀ : j 0 = 0) (hp₀ : p 0 = 1) (hk₀ : k 0 = 0) (hq₀ : q 0 = 1) :
    j d = k d := by
  let W := fun s ↦ p s * k (d-s) + j s * q (d-s)
  have hw (s : ℝ) (hs : s ∈ uIcc 0 d) : HasDerivAt W 0 s := by
    rw [uIcc_of_le hd] at hs
    have h : d-s ∈ Icc 0 d := ⟨sub_nonneg.mpr hs.2,sub_le_self d hs.1⟩
    have hφ := (hasDerivAt_id' s).const_sub d
    convert! ((hp s hs).mul ((hk _ h).comp s hφ)).add
      ((hj s hs).mul ((hq _ h).comp s hφ)) using 1
    simp only [Function.comp_apply,hrev s hs]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f':=fun _ ↦ (0:ℝ)) hw intervalIntegrable_const
  simpa [W,hj₀,hp₀,hk₀,hq₀,eq_comm,sub_eq_zero] using he

#print axioms reverse_endpoint
#print axioms kern_interval
#print axioms normalized_ivp
#print axioms identify_solution
#print axioms physical_jacobi
end Helmholtz.WFB1.Jacobi
end
