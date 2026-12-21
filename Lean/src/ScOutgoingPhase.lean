import ScHankelTransfer

/-!
Lemma 4.3, lines 928–938. Gradient of the free phase and
its uniform separation at an exterior outgoing frequency.
The opposite time sign is included by a single orientation σ.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


def freePhase (σ E : ℝ) (x η y : Plane) :=
  inner ℝ y η + σ * Real.sqrt E * ‖y - x‖

def freeGradient (σ E : ℝ) (x η y : Plane) :=
  η + (σ * Real.sqrt E / ‖y - x‖) • (y - x)

variable {σ E a R r : ℝ} {x y η : Plane}

theorem free_phase_derivative (h : y ≠ x) (σ E : ℝ) (η w : Plane) :
    HasDerivAt (fun t : ℝ ↦ freePhase σ E x η (y+t • w))
      (inner ℝ (freeGradient σ E x η y) w) 0 := by
  let f := fun t : ℝ ↦ y + t • w
  have hd : HasDerivAt f w 0 := by
    simpa [f] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add y)
  have hi := hd.inner ℝ (hasDerivAt_const (0:ℝ) η)
  have hv := hd.sub_const x
  have hp : f 0 - x ≠ 0 := by simpa [f] using sub_ne_zero.mpr h
  have ht := (hv.inner ℝ hv).sqrt (by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hp))
  have hz := hi.add (ht.const_mul (σ * Real.sqrt E))
  simp only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),f,
    zero_smul,add_zero,inner_zero_right] at hz
  unfold freePhase freeGradient
  rw [inner_add_left,real_inner_smul_left,real_inner_comm w η]
  convert hz using 1 <;> try rfl
  rw [real_inner_comm w (y-x)]
  ring

theorem radial_dot (hx : ‖x‖ ≤ R) (hy : r ≤ ‖y‖)
    (hr : 0 ≤ R) (hs : R < r) :
    (r-R)/(r+R) * ‖y‖ * ‖y-x‖ ≤ inner ℝ y (y-x) := by
  have hp : 0 < r+R := by linarith
  have h₁ : ‖y-x‖ ≤ ‖y‖+R := (norm_sub_le _ _).trans (add_le_add le_rfl hx)
  have h₂ : inner ℝ y x ≤ ‖y‖*R :=
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have h₃ : (r-R)/(r+R) * ‖y-x‖ ≤ ‖y‖-R := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hs.le),
      mul_le_mul_of_nonneg_right hy hr]
  rw [inner_sub_right,real_inner_self_eq_norm_sq]
  linarith [mul_le_mul_of_nonneg_left h₃ (norm_nonneg y)]


theorem outward_nonstationary (hσ : |σ| = 1) (ha : 0 < a) (he : a ≤ Real.sqrt E)
    (hx : ‖x‖ ≤ R) (hy : r ≤ ‖y‖) (hs : R < r)
    (hout : 0 ≤ σ * inner ℝ y η) :
    0 < a*((r-R)/(r+R)) ∧
      a*((r-R)/(r+R)) ≤ ‖freeGradient σ E x η y‖ := by
  have hR := (norm_nonneg _).trans hx
  have hY : 0 < ‖y‖ := by linarith
  have hr : 0 < r+R := by linarith
  have hp : 0 < (r-R)/(r+R) := div_pos (sub_pos.mpr hs) hr
  have hn : y ≠ x := by intro h; rw [h] at hy; linarith
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  refine ⟨mul_pos ha hp,?_⟩
  have hc : (r-R)/(r+R) * ‖y‖ ≤ inner ℝ y (y-x) / ‖y-x‖ :=
    (le_div_iff₀ hd).mpr (radial_dot hx hy hR hs)
  have hu := (mul_le_mul he hc (by positivity) (Real.sqrt_nonneg _))
  have hstep : a*((r-R)/(r+R)) * ‖y‖ ≤
      σ * inner ℝ y (freeGradient σ E x η y) := by
    rw [freeGradient,inner_add_right,real_inner_smul_right]
    have hsq : σ*σ = 1 := by rw [← sq,← sq_abs,hσ,one_pow]
    have heq : σ * (σ * Real.sqrt E / ‖y-x‖ * inner ℝ y (y-x)) =
        Real.sqrt E * (inner ℝ y (y-x) / ‖y-x‖) := by
      rw [← mul_assoc,← mul_div_assoc,← mul_assoc,hsq,one_mul]
      ring
    rw [mul_add,heq]
    linarith
  have hh : σ * inner ℝ y (freeGradient σ E x η y) ≤
      ‖y‖ * ‖freeGradient σ E x η y‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,hσ,one_mul]
    exact abs_real_inner_le_norm _ _
  exact le_of_mul_le_mul_right ((hstep.trans hh).trans_eq (mul_comm _ _)) hY

theorem free_phase_gap (hσ : |σ| = 1) (ha : 0 < a) (he : a ≤ Real.sqrt E)
    (hx : ‖x‖ ≤ R) (hy : r ≤ ‖y‖) (hs : R < r)
    (hout : 0 ≤ σ * inner ℝ y η) :
    ∃ w : Plane, ‖w‖ = 1 ∧ ∃ v : ℝ,
      HasDerivAt (fun t : ℝ ↦ freePhase σ E x η (y+t • w)) v 0 ∧
      a*((r-R)/(r+R)) ≤ v := by
  obtain ⟨hp,hg⟩ := outward_nonstationary hσ ha he hx hy hs hout
  let g := freeGradient σ E x η y
  have hd : 0 < ‖g‖ := hp.trans_le hg
  have hn : y ≠ x := by intro h; rw [h] at hy; linarith
  refine ⟨‖g‖⁻¹ • g,?_,_,free_phase_derivative hn σ E η _,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_cancel₀ hd.ne']
  · change _ ≤ inner ℝ g (‖g‖⁻¹ • g)
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hd.ne']
    exact hg

#print axioms free_phase_derivative
#print axioms radial_dot
#print axioms outward_nonstationary
#print axioms free_phase_gap

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
