import ArcClock

/- The comparison field is evaluated only along the known solution.
The correction -s|Y|²/8 vanishes at both endpoints and absorbs the
quadratic Taylor error and the two mixed terms. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

open BTwo
variable {m : Plane → ℝ} {X P γ : ℝ → Plane} {t T : ℝ}

def raySpeed (m : Plane → ℝ) (X P : ℝ → Plane) (T u : ℝ) :=
  (2*T/m (X u)) • P u

theorem at_speed (hm : Coefficient m 2) (hl : ∀ x, 1/2 ≤ m x)
    (h : solves m X P) (he : energy m X P 0 = 1) (ht : T ∈ Ioc (0:ℝ) 2)
    (u : ℝ) :
    let V := raySpeed m X P T u
    m (X u)*‖V‖^2 = 4*T^2 ∧ ‖V‖ ≤ 6 ∧
      ∀ W : Plane, 2*m (X u)*inner ℝ V W = 4*T*inner ℝ (P u) W := by
  let V := raySpeed m X P T u
  have hn := (hm.pos (X u)).ne'
  have hv : m (X u)*‖V‖^2 = 4*T^2 := by
    unfold V raySpeed
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      momentum_square hm.diff hm.pos h he u]
    field_simp
    <;> ring
  refine ⟨hv,?_,?_⟩
  · change ‖V‖ ≤ 6
    nlinarith [mul_le_mul_of_nonneg_right (hl (X u)) (sq_nonneg ‖V‖),
      pow_le_pow_left₀ ht.1.le ht.2 2]
  intro W
  rw [raySpeed,real_inner_smul_left]
  field_simp
  <;> ring

def comparison (X P γ : ℝ → Plane) (T : ℝ) (s : ℝ → ℝ) (t : ℝ) :=
  let u := T*s t
  let Y := γ t-X u
  4*T*inner ℝ (P u) Y - s t*‖Y‖^2/8

theorem comparison_derivative {s : ℝ → ℝ} {d : ℝ} {w : Plane}
    (hm : Coefficient m 2) (hl : ∀ x, 1/2 ≤ m x)
    (h : solves m X P) (he : energy m X P 0 = 1) (ht : T ∈ Ioc (0:ℝ) 2)
    (hg : HasDerivAt γ w t) (hs : HasDerivAt s d t) :
    let u := T*s t
    let V := raySpeed m X P T u
    let Y := γ t-X u
    let W := w-d • V
    HasDerivAt (comparison X P γ T s)
      (2*m (X u)*inner ℝ V W + d*‖V‖^2*fderiv ℝ m (X u) Y
        - d*‖Y‖^2/8 - s t*inner ℝ Y W/4) t := by
  let u := T*s t
  let V := raySpeed m X P T u
  let Y := fun r => γ r-X (T*s r)
  let W := w-d • V
  have hX : HasDerivAt (fun r => X (T*s r)) (d • V) t := by
    have hx := (h u).1.scomp t (hs.const_mul T)
    have hmul : (T*d) • ((2/m (X u)) • P u) = d • V := by
      unfold V raySpeed
      rw [smul_smul,smul_smul]
      congr 1
      ring
    rw [hmul] at hx
    exact hx
  have hY : HasDerivAt Y W t := hg.sub hX
  obtain ⟨v,hv,hf⟩ := (h u).2
  have hP : HasDerivAt (fun r => P (T*s r)) ((T*d) • v) t :=
    hv.scomp t (hs.const_mul T)
  have hSq : HasDerivAt (fun r => ‖Y r‖^2) (2*inner ℝ (Y t) W) t := by
    have hv' := hY.inner ℝ hY
    rw [real_inner_comm (Y t) W,← two_mul] at hv'
    simpa only [real_inner_self_eq_norm_sq] using hv'
  have hd := ((hP.inner ℝ hY).const_mul (4*T)).sub ((hs.mul hSq).div_const 8)
  have hn := (hm.pos (X u)).ne'
  have hforce : 4*T*inner ℝ ((T*d) • v) (Y t) =
      d*‖V‖^2*fderiv ℝ m (X u) (Y t) := by
    rw [real_inner_smul_left,real_inner_comm (Y t) v,hf,
      momentum_square hm.diff hm.pos h he u]
    have hv₂ : ‖V‖^2 = 4*T^2/m (X u) := by
      rw [eq_div_iff hn,mul_comm]
      exact (at_speed hm hl h he ht u).1
    rw [hv₂]
    field_simp
    <;> ring
  have hlin : 2*m (X u)*inner ℝ V W = 4*T*inner ℝ (P u) W :=
    (at_speed hm hl h he ht u).2.2 W
  change HasDerivAt (comparison X P γ T s)
    (2*m (X u)*inner ℝ V W + d*‖V‖^2*fderiv ℝ m (X u) (Y t)
      - d*‖Y t‖^2/8 - s t*inner ℝ (Y t) W/4) t
  rw [hlin,← hforce]
  convert hd using 1 <;> first | rfl | (unfold u; ring)

theorem calibration_step (hm : Coefficient m 2) (hl : ∀ x, 1/2 ≤ m x)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hD : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000)
    (h : solves m X P) (he : energy m X P 0 = 1) (ht : T ∈ Ioc (0:ℝ) 2)
    {s : ℝ → ℝ} {d L : ℝ} {w : Plane} (hs : HasDerivAt s d t)
    (hg : HasDerivAt γ w t) (hu : s t ∈ seg) (hd : 0 < d)
    (hL : m (γ t)*‖w‖^2 ≤ (L*d)^2) :
    ∃ v : ℝ, HasDerivAt (fun r => (L^2-4*T^2)*s r-comparison X P γ T s r) v t ∧
      0 ≤ v := by
  let u := T*s t
  let V := raySpeed m X P T u
  let W := w-d • V
  obtain ⟨hV,hv,_⟩ := at_speed hm hl h he ht u
  have hb := calibration_vectors hm.diff hl hf hD hu hd.le (X u) (γ t) V W hv
  rw [show d • V + W = w by unfold W; abel] at hb
  have hv' : m (X u)*‖V‖^2 = 4*T^2 := hV
  rw [hv'] at hb
  have hφ := comparison_derivative hm hl h he ht hg hs
  refine ⟨_,(hs.const_mul (L^2-4*T^2)).sub hφ,?_⟩
  apply nonneg_of_mul_nonneg_left _ hd
  dsimp only [u,V,W] at hb ⊢
  linarith

#print axioms at_speed
#print axioms comparison_derivative
#print axioms calibration_step
end Helmholtz.Concentration.Virial
end
