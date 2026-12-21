import HourAEnergy

/-!
Lemma 4.7. Normalize the two spectral rows inside the spatial double
integral. The one-sided operator is conjugated and transposed. Each
density contributes one copy of the energy cutoff. The comparison
error uses only the three separate residuals on the spatial supports.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open MeasureTheory Set Filter Metric
open Helmholtz.Paper.SmoothRows (RowFamily weighted gram)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.P1S4Integral (Field term)
open Helmholtz.P1S4Actual (Test)
open scoped Real ComplexConjugate

variable {a b h L T C A D P S Q : ℝ} {X Y J W : Kernel} {q v : Field}
    {m n p : Plane → ℝ} {χ ω : ℝ → ℝ} {R U s t : ResolvingRows} {z : Signal}

def arrivals (h : ℝ) (m : Plane → ℝ) (s : ResolvingRows) : ResolvingRows :=
  fun E => weighted m (s (Real.sqrt E/h))

def factor (h : ℝ) (χ : ℝ → ℝ) (R s : ResolvingRows) (m : Plane → ℝ)
    (E : ℝ) (x y : Plane) :=
  (χ E:ℂ)*densityPair h (R E x) (arrivals h m s E y)

theorem factor_cont (hm : Continuous m) (hs : positiveRows s) (hh : 0 < h)
    {E : ℝ} (hE : 0 < E) (χ : ℝ → ℝ) (R : ResolvingRows) (x : Plane) :
    Continuous (factor h χ R s m E x) := by
  have hu : Continuous (s (Real.sqrt E/h)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hs (y,Real.sqrt E/h) (div_pos (Real.sqrt_pos.mpr hE) hh)).comp (x := y) (f := fun z : Plane => (z,Real.sqrt E/h))
      (continuousAt_id.prodMk continuousAt_const)
  have hv : Continuous (arrivals h m s E) := hm.sqrt.smul hu
  exact continuous_const.mul ((((continuous_const.inner hv).div_const _)).div_const _)

theorem low_term (E h : ℝ) (x : Plane) (χ : ℝ → ℝ) (R U s t : ResolvingRows)
    (W : Kernel) (m n p : Plane → ℝ) (z : Signal) (q v : Field)
    (hq : ∀ y, ((p y / m y:ℝ):ℂ) = q y)
    (hv : ∀ᵐ y : Plane, z y / ((Real.sqrt (m y*n y):ℝ):ℂ) = v y) :
    lowProduct h E (χ E) m n p (W E) (R E x) (U E x)
      (s (Real.sqrt E/h)) (t (Real.sqrt E/h)) z =
      (E:ℂ)*(h:ℂ)^2*term (factor h χ R s m E x) (factor h χ U t n E x)
        (adjKernel W E) q v := by
  let L := fun y => densityPair h (R E x) (arrivals h m s E y)
  let N := fun y => densityPair h (U E x) (arrivals h n t E y)
  have he : term (factor h χ R s m E x) (factor h χ U t n E x) (adjKernel W E) q v =
      (χ E:ℂ)^2*term L N (adjKernel W E) q v := by
    simpa only [one_mul,mul_one,sq] using!
      scalar_term (χ E:ℂ) (χ E:ℂ) 1 L N (adjKernel W E) q v
  rw [he,lowProduct,← mul_assoc]
  apply congrArg (fun u => (E:ℂ)*(h:ℂ)^2*(χ E:ℂ)^2*u)
  unfold term
  apply integral_congr_ae
  filter_upwards [hv] with y hy
  rw [hy,mul_comm (v y),mul_assoc]
  apply congrArg (fun u => N y*(v y*u))
  apply integral_congr_ae
  filter_upwards with u
  rw [hq,mul_assoc]
  rfl

def cap (T D C P : ℝ) := timeCap T D C + volume.real (times T)*D*C + P

theorem cap_nn (T : ℝ) (hd : 0 ≤ D) (hc : 0 ≤ C) (hp : 0 ≤ P) :
    0 ≤ cap T D C P := by
  have := time_cap_nn T hd hc
  unfold cap
  positivity

theorem middle_cap (hh : 0 < h) (hd : 0 ≤ D) (hc : 0 ≤ C)
    (hs : ∀ t ∉ times T, ω t = 0) (hd' : ∀ t ∈ times T, |ω t| ≤ D)
    (hb : ∀ t ∈ times T, ∀ x y, ‖J t x y‖ ≤ C*(h⁻¹)^2)
    (E : ℝ) (z y : Plane) :
    ‖middle J ω h E z y‖ ≤ volume.real (times T)*D*C*(h⁻¹)^3 := by
  rw [middle_identity hs,norm_mul,Complex.norm_conj,norm_div,Complex.norm_I,
    Complex.norm_of_nonneg hh.le,one_div]
  have hg (t : ℝ) (ht : t ∈ future T) :
      ‖conj (oscillation h E ω t)*J t z y‖ ≤ D*(C*(h⁻¹)^2) := by
    rw [norm_mul,Complex.norm_conj,oscillation_norm]
    exact mul_le_mul (hd' _ ht.2) (hb _ ht.2 _ _) (norm_nonneg _) hd
  have ha := average_bound (by positivity : 0 ≤ D*(C*(h⁻¹)^2))
    (measurableSet_Ioi.inter measurableSet_Icc) (show future T ⊆ times T from inter_subset_right) hg
  exact (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hh.le)).trans_eq (by ring)

def Selected (T h C : ℝ) (X : Kernel) : Prop :=
  joint X ∧ ∀ t ∈ times T, ∀ x y, ‖X t x y‖ ≤ C*(h⁻¹)^2

def DensityError (h E P : ℝ) (L F q : Field) : Prop :=
  ∀ z, q z ≠ 0 → ‖L z-F z‖ ≤ P*h^8

theorem from_windowLoss (hl : windowLoss a b h 7 P χ ω R (arrivals h m s) X)
    {E : ℝ} (hE : E ∈ Icc (a^2) (b^2)) (x : Plane) (q : Field) :
    DensityError h E P (factor h χ R s m E x) (timeKernel h ω X E x) q := by
  intro z _
  simpa only [factor,show (7+1:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.rpow_natCast] using
    hl.1 E hE x z

theorem combine_legs (hh : 0 < h) (hu : h ≤ 1)
    (hd : 0 ≤ D) (hc : 0 ≤ C) (hp : 0 ≤ P)
    (hω : Continuous ω) (hs : ∀ t ∉ times T, ω t = 0) (hd' : ∀ t ∈ times T, |ω t| ≤ D)
    (hX : Selected T h C X) (hY : Selected T h C Y) (hJ : Selected T h C J)
    {E : ℝ} {x : Plane} {L N : Field}
    (hl : Continuous L) (hn : Continuous N) (hw : joint W)
    (h₁ : DensityError h E P L (timeKernel h ω X E x) q)
    (h₂ : DensityError h E P N (timeKernel h ω Y E x) v)
    (h₃ : ∀ z y, q z ≠ 0 → v y ≠ 0 → ‖W E y z - upperTime h ω (adjKernel J) E y z‖ ≤ P*h^8) :
    LegErrors q v L N (timeKernel h ω X E x) (timeKernel h ω Y E x)
      (adjKernel W E) (middle J ω h E) h (cap T D C P) := by
  have hT := time_cap_nn T hd hc
  have hV : 0 ≤ volume.real (times T)*D*C := by positivity
  have hp' : P ≤ cap T D C P := le_add_of_nonneg_left (by positivity)
  have hb : timeCap T D C + P ≤ cap T D C P :=
    add_le_add (le_add_of_nonneg_right hV) le_rfl
  have hsmall : h^8 ≤ (h⁻¹)^3 :=
    (pow_le_one₀ hh.le hu).trans (one_le_pow₀ ((one_le_inv₀ hh).mpr hu))
  have bound (U : Kernel) (hU : Selected T h C U) (u : Plane) :=
    time_integral_cap hh hd hc hU.1 hω hs hd' hU.2 x u E
  have control (U : Kernel) (hU : Selected T h C U) (u : Plane) (a : ℂ)
      (ha : ‖a-timeKernel h ω U E x u‖ ≤ P*h^8) :
      ‖a‖ ≤ cap T D C P*(h⁻¹)^3 := by
    refine (norm_le_norm_sub_add a (timeKernel h ω U E x u)).trans ?_
    rw [add_comm]
    refine (add_le_add (bound U hU u) (ha.trans (mul_le_mul_of_nonneg_left hsmall hp))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have hW : Continuous (Function.uncurry (adjKernel W E)) :=
    continuous_star.comp (hw.comp
      (by fun_prop : Continuous (fun p : Plane × Plane => (E,p.2,p.1))))
  have hP := mul_le_mul_of_nonneg_right hp' (pow_nonneg hh.le 8)
  refine ⟨hl,hn,hW,fun z hz => control X hX z _ (h₁ z hz),
    fun y hy => control Y hY y _ (h₂ y hy),?_,?_,
    fun z hz => (h₁ z hz).trans hP,fun y hy => (h₂ y hy).trans hP,?_⟩
  · intro y _
    exact (bound Y hY y).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right hp).trans hb) (by positivity))
  · intro z y _ _
    have hcost : volume.real (times T)*D*C ≤ cap T D C P :=
      (le_add_of_nonneg_left hT).trans (le_add_of_nonneg_right hp)
    exact (middle_cap hh hd hc hs hd' hJ.2 E z y).trans
      (mul_le_mul_of_nonneg_right hcost (by positivity))
  · intro z y hz hy
    rw [adjKernel,middle,← map_sub,Complex.norm_conj]
    exact (h₃ z y hz hy).trans hP

end Helmholtz.Nontrapping.ShellGain.Causal
end
