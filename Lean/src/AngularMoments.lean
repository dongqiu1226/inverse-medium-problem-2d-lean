import AngularMode

/-!
Lemma 5.8. Classification C. Exact angular cancellation for the concrete
annular mode. All measure changes are the isometries of AngularMode.
-/

noncomputable section
namespace Helmholtz.Concentration.Angular
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ComplexConjugate Real

theorem square_integrable (N : ℕ) :
    Integrable (fun z : Plane => (mode N z)^2) volume := by
  have hc := (mode_smooth N).continuous.pow 2
  exact hc.integrable_of_hasCompactSupport (compact_of_off fun z hz => by
    simp [mode_zero N (Or.inr hz)])

theorem square_pos (N : ℕ) : 0 < ∫ z : Plane, (mode N z)^2 := by
  have hc := (mode_smooth N).continuous.pow 2
  have hs : HasCompactSupport (fun z => (mode N z)^2) :=
    compact_of_off fun z hz => by simp [mode_zero N (Or.inr hz)]
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := (!₂[1/6,0] : Plane)) hs (fun z => sq_nonneg _) (by rw [mode_at_center]; norm_num)

/-- Rotation by one quarter of the angular period makes the real and
imaginary quadratures exchange roles, preserving area exactly. -/
theorem half_energy {N : ℕ} (hN : 0 < N) :
    2 * (∫ z : Plane, (mode N z)^2) = ∫ z : Plane, (radial z)^2 := by
  obtain ⟨u,hu,h⟩ := phase_root hN (π/2)
  have hi : u^N = Complex.I := by
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I] using h
  have hid (z : Plane) :
      (mode N z)^2 + (mode N (rot u z))^2 = (radial z)^2 := by
    rw [← pure_norm N z,Complex.sq_norm,Complex.normSq_apply]
    simp [mode,rotate_pure N hu,hi,Complex.mul_re]
    <;> ring
  have hm := square_integrable N
  have hj := (rot_measure hu).integrable_comp_of_integrable hm
  calc
    _ = (∫ z : Plane, (mode N z)^2) + ∫ z : Plane, (mode N (rot u z))^2 := by
      rw [integral_rotate hu hm,two_mul]
    _ = ∫ z : Plane, (mode N z)^2 + (mode N (rot u z))^2 :=
      (integral_add hm hj).symm
    _ = _ := integral_congr_ae (Eventually.of_forall hid)

theorem energy_constant :
    ∃ E : ℝ, 0 < E ∧ ∀ N : ℕ, 0 < N → (∫ z : Plane, (mode N z)^2) = E := by
  refine ⟨_,square_pos 1,?_⟩
  intro N hN
  linarith only [half_energy hN,half_energy (N := 1) (by norm_num)]

theorem conj_unit {u : ℂ} (hu : ‖u‖ = 1) : u * conj u = 1 := by
  have hn := Complex.sq_norm u
  rw [hu,Complex.normSq_apply] at hn
  apply Complex.ext
  · simp [Complex.mul_re]
    <;> nlinarith
  · simp [Complex.mul_im]
    <;> ring

/-- Complex polarization without choosing an angle at the origin. -/
theorem dot_complex (z ξ : Plane) :
    2 * (inner ℝ z ξ : ℂ) = conj (coord ξ) * coord z + coord ξ * conj (coord z) := by
  apply Complex.ext <;>
    simp [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,coord,
      Complex.mul_re,Complex.mul_im] <;> ring

def tensor (N p q j : ℕ) (ξ z : Plane) : ℂ :=
  (inner ℝ z ξ : ℂ)^j * ((coord z)^p * (conj (coord z))^q * pureMode N z)

theorem tensor_integrable (N p q j : ℕ) (ξ : Plane) :
    Integrable (tensor N p q j ξ) volume := by
  have hc := coord_smooth.continuous
  have hp := (pure_smooth N).continuous
  have ht : Continuous (tensor N p q j ξ) := by
    unfold tensor
    fun_prop
  exact ht.integrable_of_hasCompactSupport (compact_of_off fun z hz => by
    simp [tensor,pure_zero N (Or.inr hz)])

/-- For this one pair of monomial degrees the anti-periodic rotation
has order N+p-q, positive by degree counting. No primitive-root lemma
or division by a potentially vanishing angular separation is required. -/
theorem monomial_zero {N p q : ℕ} (h : p+q < N) (ξ : Plane) :
    (∫ z : Plane, tensor N p q 0 ξ z) = 0 := by
  obtain ⟨u,hu,hneg⟩ := negative_root (show 0 < N+p-q by omega)
  have hc : u^p * (conj u)^q * u^N = -1 := by
    calc
      _ = u^(N+p) * (conj u)^q := by rw [pow_add]; ring
      _ = u^(N+p-q) * (u * conj u)^q := by
        rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel (show q ≤ N+p by omega)]
      _ = _ := by rw [conj_unit hu,one_pow,mul_one,hneg]
  have he (z : Plane) : tensor N p q 0 ξ (rot u z) = -tensor N p q 0 ξ z := by
    calc
      _ = (u^p * (conj u)^q * u^N) * tensor N p q 0 ξ z := by
        simp only [tensor,pow_zero,one_mul,coord_rot,map_mul,rotate_pure N hu,mul_pow]
        ring
      _ = _ := by rw [hc,neg_one_mul]
  have hz : (∫ z : Plane, tensor N p q 0 ξ z) = -(∫ z : Plane, tensor N p q 0 ξ z) := by
    calc
      _ = ∫ z : Plane, tensor N p q 0 ξ (rot u z) :=
        (integral_rotate hu (tensor_integrable N p q 0 ξ)).symm
      _ = ∫ z : Plane, -tensor N p q 0 ξ z :=
        integral_congr_ae (Eventually.of_forall he)
      _ = _ := integral_neg _
  have h₂ : (2:ℂ) * (∫ z : Plane, tensor N p q 0 ξ z) = 0 := by
    linear_combination hz
  exact (mul_eq_zero.mp h₂).resolve_left (by norm_num)

/-- Reduce one power of the real plane-wave phase at a time. Thus the
cancellation proof uses ordinary integrals of compact smooth functions. -/
theorem tensor_zero (N j : ℕ) (ξ : Plane) :
    ∀ p q : ℕ, p+q+j < N → (∫ z : Plane, tensor N p q j ξ z) = 0 := by
  induction j with
  | zero =>
    intro p q h
    exact monomial_zero (p := p) (q := q) h ξ
  | succ j ih =>
    intro p q h
    have he (z : Plane) : 2 * tensor N p q (j+1) ξ z =
        conj (coord ξ) * tensor N (p+1) q j ξ z +
        coord ξ * tensor N p (q+1) j ξ z := by
      calc
        _ = (2 * (inner ℝ z ξ : ℂ)) * tensor N p q j ξ z := by
          unfold tensor
          rw [pow_succ]
          ring
        _ = _ := by
          rw [dot_complex]
          simp only [tensor,pow_succ]
          ring
    have h₂ : (2:ℂ) * (∫ z : Plane, tensor N p q (j+1) ξ z) = 0 := by
      rw [← integral_const_mul]
      calc
        _ = ∫ z : Plane, conj (coord ξ) * tensor N (p+1) q j ξ z +
              coord ξ * tensor N p (q+1) j ξ z :=
          integral_congr_ae (Eventually.of_forall he)
        _ = 0 := by
          rw [integral_add ((tensor_integrable N (p+1) q j ξ).const_mul _)
            ((tensor_integrable N p (q+1) j ξ).const_mul _),
            integral_const_mul,integral_const_mul,ih (p+1) q (by omega),
            ih p (q+1) (by omega)]
          ring
    exact (mul_eq_zero.mp h₂).resolve_left (by norm_num)

theorem phase_moment {N j : ℕ} (hj : j < N) (ξ : Plane) :
    (∫ z : Plane, (inner ℝ z ξ)^j * mode N z) = 0 := by
  have hi := tensor_integrable N 0 0 j ξ
  calc
    _ = ∫ z : Plane, Complex.reCLM (tensor N 0 0 j ξ z) := by
      apply integral_congr_ae
      filter_upwards with z
      simp [tensor,mode,← Complex.ofReal_pow,Complex.mul_re]
    _ = _ := by
      rw [Complex.reCLM.integral_comp_comm hi,tensor_zero N j ξ 0 0 (by omega)]
      exact map_zero _

theorem phase_moment_complex {N j : ℕ} (hj : j < N) (ξ : Plane) :
    (∫ z : Plane, (inner ℝ z ξ : ℂ)^j * (mode N z : ℂ)) = 0 := by
  let f := fun z : Plane => (inner ℝ z ξ)^j * mode N z
  have hm := (mode_smooth N).continuous
  have hf : Continuous f := by unfold f; fun_prop
  have hi : Integrable f volume := hf.integrable_of_hasCompactSupport
    (compact_of_off fun z hz => by simp [f,mode_zero N (Or.inr hz)])
  calc
    _ = ∫ z : Plane, Complex.ofRealCLM (f z) := by
      apply integral_congr_ae
      filter_upwards with z
      simp [f]
    _ = _ := by
      rw [Complex.ofRealCLM.integral_comp_comm hi]
      have he : (∫ z : Plane, f z) = 0 := phase_moment hj ξ
      rw [he,map_zero]

#print axioms square_integrable
#print axioms square_pos
#print axioms half_energy
#print axioms energy_constant
#print axioms conj_unit
#print axioms dot_complex
#print axioms tensor_integrable
#print axioms monomial_zero
#print axioms tensor_zero
#print axioms phase_moment
#print axioms phase_moment_complex
end Helmholtz.Concentration.Angular
end
