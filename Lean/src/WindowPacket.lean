import WindowFullStone

/-!
Lemma 4.3. Energy averaging for finite-time resolvent pieces.
An energy packet need only have an explicit sequence of derivatives
on its integration interval. The endpoint values must vanish.
No assertion about pointwise spectral decay is made here.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open Set MeasureTheory

def oscillation (r k : ℝ) : ℂ := Complex.exp ((k : ℂ) * ((r : ℂ) * Complex.I))

def packet (a b : ℝ) (w : ℝ → ℂ) (r : ℝ) :=
  ∫ k in Ioc a b, w k * oscillation r k

theorem oscillatory_deriv (r k : ℝ) :
    HasDerivAt (oscillation r) (oscillation r k * ((r : ℂ) * Complex.I)) k := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 k := by
    simpa using! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt k (hasDerivAt_id' k)
  simpa [oscillation] using! (h.mul_const ((r : ℂ) * Complex.I)).cexp

theorem packet_step {a b : ℝ} (hab : a ≤ b) {w w' : ℝ → ℂ}
    (hc : Continuous w) (hc' : Continuous w')
    (hd : ∀ x ∈ Icc a b, HasDerivAt w (w' x) x)
    (ha : w a = 0) (hb : w b = 0) (r : ℝ) :
    packet a b w' r = -((r : ℂ)*Complex.I) * packet a b w r := by
  let p := (r : ℂ)*Complex.I
  let F := fun k => w k * oscillation r k
  let G := fun k => w' k * oscillation r k
  have hosc : Continuous (oscillation r) := continuous_iff_continuousAt.mpr
    fun x => (oscillatory_deriv r x).continuousAt
  have hF : Continuous F := hc.mul hosc
  have hG : Continuous G := hc'.mul hosc
  have hdiff (k : ℝ) (hk : k ∈ uIcc a b) :
      HasDerivAt F (G k + p * F k) k := by
    rw [uIcc_of_le hab] at hk
    have he := (hd k hk).mul (oscillatory_deriv r k)
    convert! he using 1
    unfold p F G
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
    ((hG.add (continuous_const.mul hF)).intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le hab,
    integral_add (g := fun x => p * F x) (hG.intervalIntegrable a b).1
      (((continuous_const : Continuous (fun _ : ℝ => p)).mul hF).intervalIntegrable a b).1,
    integral_const_mul] at hint
  have hzero : F b - F a = 0 := by simp [F,ha,hb]
  rw [hzero] at hint
  rw [neg_mul,eq_neg_iff_add_eq_zero]
  exact hint

theorem packet_moment {a b : ℝ} (hab : a ≤ b) (w : ℕ → ℝ → ℂ)
    (hc : ∀ j, Continuous (w j))
    (hd : ∀ j x, x ∈ Icc a b → HasDerivAt (w j) (w (j+1) x) x)
    (edge : ∀ j, w j a = 0 ∧ w j b = 0) (r : ℝ) (n : ℕ) :
    |r|^n * ‖packet a b (w 0) r‖ ≤ ∫ k in Ioc a b, ‖w n k‖ := by
  have he (j : ℕ) : ‖packet a b (w j) r‖ = |r|^j * ‖packet a b (w 0) r‖ := by
    induction j with
    | zero => rw [pow_zero,one_mul]
    | succ j ih =>
      rw [packet_step hab (hc j) (hc (j+1)) (hd j) (edge j).1 (edge j).2 r,
        norm_mul,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,ih,pow_succ]
      ring
  rw [← he n]
  unfold packet
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp [oscillation,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem damp_energy (σ h k ε t : ℝ) :
    damp σ h k ε t = oscillation (σ*t/h) k * damp σ h 0 ε t := by
  unfold damp oscillation
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  unfold rate pole
  push_cast
  ring


def averagedDrive (U : ℝ → Op) (σ h ε a b : ℝ) (w : ℝ → ℂ)
    (f g : Signal) (t : ℝ) :=
  ∫ k in Ioc a b, w k * inner ℂ g (drive U σ h k ε f t)

theorem averaged_formula (U : ℝ → Op) (σ h ε a b : ℝ) (w : ℝ → ℂ)
    (f g : Signal) (t : ℝ) :
    averagedDrive U σ h ε a b w f g t =
      packet a b w (σ*t/h) * inner ℂ g (drive U σ h 0 ε f t) := by
  rw [averagedDrive,packet,← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [drive,wave,damp_energy σ h k,inner_smul_right]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {σ h ε : ℝ} {U : ℝ → Op}

theorem packet_scale (n : ℕ) {h T t H s : ℝ}
    (hh : 0 < h) (ht : 0 < T) (ht' : T ≤ t) (hs : 0 ≤ s)
    (hraw : (t/h)^(n+2)*s ≤ H) :
    s*h⁻¹ ≤ H*h^(n+1)/T^n * (1/t^2) := by
  have ht₀ := ht.trans_le ht'
  rw [div_pow,div_mul_eq_mul_div] at hraw
  have hu := (div_le_iff₀ (by positivity : 0 < h^(n+2))).mp hraw
  have hv : T^n * (t^2*s) ≤ H*h^(n+2) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le ht' n) (by positivity : 0 ≤ t^2*s)).trans ?_
    rwa [← mul_assoc,← pow_add]
  rw [show n+2 = n+1+1 by omega,pow_succ h (n+1)] at hv
  field_simp [hh.ne',ht.ne',ht₀.ne']
  nlinarith only [hv]

theorem averaged_bound
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t)) (hσ : |σ| = 1)
    (hh : 0 < h) (he : 0 ≤ ε)
    {a b T t : ℝ} (hab : a ≤ b) (ht : 0 < T) (ht' : T ≤ t)
    (w : ℕ → ℝ → ℂ) (hc : ∀ j, Continuous (w j))
    (hd : ∀ j x, x ∈ Icc a b → HasDerivAt (w j) (w (j+1) x) x)
    (edge : ∀ j, w j a = 0 ∧ w j b = 0) (f g : Signal) (n : ℕ) :
    ‖averagedDrive U σ h ε a b (w 0) f g t‖ ≤
      ((∫ k in Ioc a b, ‖w (n+2) k‖) * h^(n+1)/T^n * ‖f‖ * ‖g‖) * (1/t^2) := by
  have ht₀ := ht.trans_le ht'
  have hm := packet_moment hab w hc hd edge (σ*t/h) (n+2)
  rw [abs_div,abs_mul,hσ,one_mul,abs_of_pos ht₀,abs_of_pos hh] at hm
  have hl := packet_scale n hh ht ht' (norm_nonneg _) hm
  have hb : ‖drive U σ h 0 ε f t‖ ≤ h⁻¹*‖f‖ := by
    rw [drive,wave,norm_smul,norm_smul,rate_norm hσ hh,damp_norm hσ,evolution_norm ev]
    have ha : Real.exp (-(ε*t/h)) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg (mul_nonneg he ht₀.le) hh.le))
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ha) (by positivity)
  rw [averaged_formula,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (norm_nonneg _)).trans ?_
  calc
    _ = (‖packet a b (w 0) (σ*t/h)‖*h⁻¹)*(‖f‖*‖g‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ ‖f‖*‖g‖)).trans_eq (by ring)

#print axioms oscillatory_deriv
#print axioms packet_step
#print axioms packet_moment
#print axioms damp_energy
#print axioms averaged_formula
#print axioms packet_scale
#print axioms averaged_bound

end Helmholtz.Nontrapping.WindowCommutators.Stone
end
