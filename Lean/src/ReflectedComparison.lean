import ReflectedEnergy

/- A calibration inequality for arbitrary competitors with fixed
endpoints. There is no assertion that a reflected path stays in the
disk. The comparison is along a solution in the globally extended
medium, and hence applies even if the test curve exits the disk. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

variable {n : Plane → ℝ} {X P γ : ℝ → Plane} {x y : Plane} {S : ℝ}

theorem barrier_deriv (hn : Coefficient n 2) (hl : ∀ z, 1/2 ≤ n z)
    (hf : ∀ z w, |n z-n w| ≤ ‖z-w‖/2000)
    (hD : ∀ z w, ‖fderiv ℝ n z-fderiv ℝ n w‖ ≤ ‖z-w‖/2000)
    (hj : joins n x y X P S) {t : ℝ} {v : Plane}
    (ht : t ∈ seg) (hv : HasDerivAt γ v t) :
    ∃ a : ℝ, HasDerivAt (comparison X P γ S (fun u => u)) a t ∧
      4*S^2+a ≤ n (γ t)*‖v‖^2 := by
  obtain ⟨hs,_,_,h,he,_⟩ := hj
  let E := n (γ t)*‖v‖^2
  have hE : 0 ≤ E := mul_nonneg (hn.pos _).le (sq_nonneg _)
  obtain ⟨b,hb,hb'⟩ := calibration_step hn hl hf hD h he hs
    (hasDerivAt_id' t) hv ht zero_lt_one (L := Real.sqrt E) (by
      rw [mul_one,Real.sq_sqrt hE]
      <;> exact le_rfl)
  have ha := ((hasDerivAt_id' t).const_mul ((Real.sqrt E)^2-4*S^2)).sub hb
  simp only [mul_one,Real.sq_sqrt hE,Pi.sub_def,sub_sub_cancel] at ha
  exact ⟨_,ha,by change 4*S^2 + (E - 4*S^2 - b) ≤ E; linarith⟩

theorem barrier_ends (hj : joins n x y X P S) (hx : γ 0 = x) (hy : γ 1 = y) :
    comparison X P γ S (fun u => u) 0 = 0 ∧
    comparison X P γ S (fun u => u) 1 = 0 := by
  simp [comparison,hj.2.1,hj.2.2.1,hx,hy]

theorem comparison_integrated {Y V : ℝ → Plane} {f : ℝ → ℝ} {L : ℝ} {D : Plane}
    (hn : Coefficient n 2) (hl : ∀ z, 1/2 ≤ n z)
    (hf : ∀ z w, |n z-n w| ≤ ‖z-w‖/2000)
    (hD : ∀ z w, ‖fderiv ℝ n z-fderiv ℝ n w‖ ≤ ‖z-w‖/2000)
    (hj : joins n x y X P S) (hx : γ 0 = x) (hy : γ 1 = y)
    (h₀ : Y 0 = 0) (h₁ : Y 1 = 0) (hc : Continuous f)
    (h : ∀ t ∈ seg, HasDerivAt Y (V t) t ∧ HasDerivAt γ (D-V t) t ∧
      n (γ t)*‖D-V t‖^2 + 4*inner ℝ D (V t) + 2*f t*‖D‖^2 ≤ L) :
    4*S^2 + 2*‖D‖^2*(∫ t in (0:ℝ)..1, f t) ≤ L := by
  let B := comparison X P γ S (fun u => u)
  let F := fun t : ℝ => (L-4*S^2)*t - B t - 4*inner ℝ D (Y t) -
    2*‖D‖^2*(∫ s in (0:ℝ)..t, f s)
  have hF : F 0 ≤ F 1 := by
    apply ordered_radial zero_le_one
    intro t ht
    obtain ⟨hY,hγ,hb⟩ := h t ht
    obtain ⟨a,ha,hu⟩ := barrier_deriv hn hl hf hD hj ht hγ
    have hm : HasDerivAt (fun s => inner ℝ D (Y s)) (inner ℝ D (V t)) t := by
      simpa only [inner_zero_left,zero_add,add_zero] using (hasDerivAt_const t D).inner ℝ hY
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    refine ⟨_,((((hasDerivAt_id' t).const_mul (L-4*S^2)).sub ha).sub
      (hm.const_mul 4)).sub (hi.const_mul (2*‖D‖^2)),?_⟩
    linarith
  obtain ⟨ha,hb⟩ := barrier_ends hj hx hy
  simp only [F,B,h₀,h₁,ha,hb,inner_zero_right,intervalIntegral.integral_same,
    mul_zero,mul_one,sub_zero] at hF
  linarith

theorem reflection_data {T : ℝ} (h : solves n X P) (hx : X 0 = x) (hy : X T = y) :
    let Y := fun t => X (T*t) - chord x y t
    let V := fun t => raySpeed n X P T (T*t)-(y-x)
    let γ := fun t => chord x y t - Y t
    Y 0 = 0 ∧ Y 1 = 0 ∧ γ 0 = x ∧ γ 1 = y ∧
    ∀ t : ℝ, HasDerivAt Y (V t) t ∧ HasDerivAt γ ((y-x)-V t) t := by
  let Y := fun t => X (T*t) - chord x y t
  have hy₀ : Y 0 = 0 := by simp [Y,chord,hx]
  have hy₁ : Y 1 = 0 := by simp [Y,chord,hy]
  refine ⟨hy₀,hy₁,?_,?_,?_⟩
  · simp [chord,hx]
  · simp [chord,hy]
  intro t
  have hc : HasDerivAt (chord x y) (y-x) t := by
    simpa only [one_smul,chord] using! (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  have hY := (reparam_ray h T t).sub hc
  exact ⟨hY,hc.sub hY⟩

#print axioms barrier_deriv
#print axioms barrier_ends
#print axioms comparison_integrated
#print axioms reflection_data
end Helmholtz.Concentration.Virial
end
