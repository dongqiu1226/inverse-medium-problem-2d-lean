import ScMedia

/-!
Lemma 4.2, lines 855–879. Geometry of the nested moving
cutoffs. The squared radial variable is smooth even at the
centre. All geometric widths, except the number of inner
layers and their smoothing parameter, are independent of N.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def tubeRadius (r ε T s : ℝ) := r + 3*ε*(T-s)

def tubeOffset (b v : V) (T s : ℝ) (z : V) := z - b - (s-T) • v

def tubeRatio (r ε T : ℝ) (b v : V) (s : ℝ) (z : V) :=
  ‖tubeOffset b v T s z‖^2 / (tubeRadius r ε T s)^2

def radialFlux (w u : V) (R ε : ℝ) :=
  ((inner ℝ u w + inner ℝ w u)*R^2 -
    ‖w‖^2*((-3*ε)*R+R*(-3*ε))) / (R^2)^2

variable {r R ε T s d θ : ℝ}

theorem radius_lower (hε : 0 ≤ ε) (hs : s ≤ T) (r : ℝ) :
    r ≤ tubeRadius r ε T s :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hs))

theorem radius_upper (hε : 0 ≤ ε) (hs : 0 ≤ s) (ht : T ≤ d) (r : ℝ) :
    tubeRadius r ε T s ≤ r + 3*ε*d :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem ratio_derivative (hr : 0 < r) (hε : 0 ≤ ε) (hs : s ≤ T) (b v z y : V) :
    HasDerivAt (fun t => tubeRatio r ε T b v t (z + (t-s) • y))
      (radialFlux (tubeOffset b v T s z) (y-v) (tubeRadius r ε T s) ε) s := by
  have hp : 0 < tubeRadius r ε T s := hr.trans_le (radius_lower hε hs r)
  have hR : HasDerivAt (tubeRadius r ε T) (-3*ε) s := by
    have h := (((hasDerivAt_id' s).const_sub T).const_mul (3*ε)).const_add r
    simpa only [tubeRadius,mul_neg,mul_one,neg_mul] using! h
  let F := fun t => tubeOffset b v T t (z + (t-s) • y)
  have hF : HasDerivAt F (y-v) s := by
    have h := ((((hasDerivAt_id' s).sub_const s).smul_const y).const_add z).sub_const b
    simpa using! h.sub (((hasDerivAt_id' s).sub_const T).smul_const v)
  have h := (hF.inner ℝ hF).div (hR.mul hR) (mul_ne_zero hp.ne' hp.ne')
  simpa only [F,real_inner_self_eq_norm_sq,sub_self,zero_smul,add_zero,
    tubeRatio,radialFlux,sq,Pi.mul_apply,add_comm] using! h

theorem flux_nonneg (w u : V) (hR : 0 < R) (hε : 0 ≤ ε)
    (hu : ‖u‖ ≤ ε) (hw : R/2 ≤ ‖w‖) : 0 ≤ radialFlux w u R ε := by
  have hlo : -(ε*‖w‖) ≤ inner ℝ u w :=
    (abs_le.mp ((abs_real_inner_le_norm u w).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))).1
  have hh : 0 ≤ inner ℝ u w * R + 3*ε*‖w‖^2 := by
    have ha := mul_le_mul_of_nonneg_right hlo hR.le
    have hb : 0 ≤ ε * ‖w‖ * (3*‖w‖ - R) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  rw [radialFlux,real_inner_comm u w]
  apply div_nonneg _ (sq_nonneg _)
  convert mul_nonneg (show 0 ≤ 2*R by positivity) hh using 1
  ring

theorem transition_radius (w : V) (hR : 0 < R) (hθ : θ < 1/2)
    (ht : (1-θ)^2 ≤ ‖w‖^2 / R^2) : R/2 ≤ ‖w‖ := by
  have hs := (le_div_iff₀ (sq_pos_of_pos hR)).mp ht
  have hsq : (R/2)^2 ≤ (1-θ)^2 * R^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [mul_pos (sub_pos.mpr hθ) hR]) 2
  nlinarith [norm_nonneg w]


/-- A smooth one-variable cutoff with explicit transition.
Only a standard scalar bump is required. -/
structure TubeCutoff (θ : ℝ) (a : ℝ → ℝ) : Prop where
  regular : ContDiff ℝ ∞ a
  nonneg : ∀ x, 0 ≤ a x
  inside : ∀ x, x ≤ (1-θ)^2 → a x = 1
  outside : ∀ x, 1 ≤ x → a x = 0
  decreases : ∀ x, deriv a x ≤ 0
  transition : ∀ x, deriv a x ≠ 0 → (1-θ)^2 ≤ x ∧ x ≤ 1

def moving (a : ℝ → ℝ) (r ε T : ℝ) (b v : V) (s : ℝ) (z : V) :=
  a (tubeRatio r ε T b v s z)

def transport (Y : V → V) (A : ℝ → V → ℝ) (s : ℝ) (z : V) :=
  deriv (fun t => A t (z + (t-s) • Y z)^2) s

theorem shell_size (b v z : V) (hR : 0 < tubeRadius r ε T s)
    (ht : tubeRatio r ε T b v s z ≤ 1) :
    ‖tubeOffset b v T s z‖ ≤ tubeRadius r ε T s := by
  have hs := (div_le_iff₀ (sq_pos_of_pos hR)).mp ht
  nlinarith [norm_nonneg (tubeOffset b v T s z)]

theorem cutoff_transport {a : ℝ → ℝ} (ha : TubeCutoff θ a) (hθ : θ < 1/2)
    (hr : 0 < r) (hε : 0 ≤ ε) (hs : s ≤ T) (b v : V) (Y : V → V)
    (hv : ∀ z, ‖tubeOffset b v T s z‖ ≤ tubeRadius r ε T s → ‖Y z - v‖ ≤ ε)
    (z : V) : transport Y (moving a r ε T b v) s z ≤ 0 := by
  have hR : 0 < tubeRadius r ε T s := hr.trans_le (radius_lower hε hs r)
  let q := tubeRatio r ε T b v s z
  let w := tubeOffset b v T s z
  let g := radialFlux w (Y z-v) (tubeRadius r ε T s) ε
  have hd := ratio_derivative hr hε hs b v z (Y z)
  have hj := (((ha.regular.differentiable (by simp)) _).hasDerivAt.comp s hd).pow 2
  have he : transport Y (moving a r ε T b v) s z = 2*a q*(deriv a q*g) := by
    simpa only [transport,moving,Function.comp_apply,q,g,w,sub_self,zero_smul,add_zero,
      Nat.cast_ofNat,show (2:ℕ)-1=1 by norm_num,pow_one,mul_assoc] using! hj.deriv
  rw [he]
  by_cases hz : deriv a q = 0
  · rw [hz,zero_mul,mul_zero]
  have ht := ha.transition q hz
  have hu := shell_size b v z hR ht.2
  have hw := transition_radius w hR hθ ht.1
  have hg := flux_nonneg w (Y z-v) hR hε (hv z hu) hw
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (ha.nonneg _))
    (mul_nonpos_of_nonpos_of_nonneg (ha.decreases _) hg)

#print axioms radius_lower
#print axioms radius_upper
#print axioms ratio_derivative
#print axioms flux_nonneg
#print axioms transition_radius
#print axioms shell_size
#print axioms cutoff_transport

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
