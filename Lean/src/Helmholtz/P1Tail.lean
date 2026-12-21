import Helmholtz.P1Short

/-!
Lemma 4.7, lines 1163–1174. Category C.
Here a and g are already in Fourier space. The proof starts with
a pointwise Fourier multiplier bound, not an integrated tail.
We sacrifice one power in the L¹ estimate by using a fixed integrable
weight, then choose the integration-by-parts order to compensate for it.
-/
noncomputable section
open Set MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Short
namespace Helmholtz.P1Tail

def exterior (r : ℝ) := {x : Plane | r ≤ ‖x‖}

theorem exterior_meas (r : ℝ) : MeasurableSet (exterior r) :=
  measurableSet_le measurable_const measurable_norm

def conv (g a : Plane → ℂ) (x : Plane) : ℂ := ∫ y, g y * a (x-y)

theorem conv_integrable {g a : Plane → ℂ} (hg : Integrable g) (ha : Integrable a) :
    Integrable (conv g a) := by
  exact (hg.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) ha).integral_prod_left

theorem norm_conv {g a : Plane → ℂ} (hg : Integrable g) (ha : Integrable a) :
    (∫ x, ‖conv g a x‖) ≤ (∫ y, ‖g y‖) * ∫ z, ‖a z‖ := by
  let W : Plane × Plane → ℝ := fun p => ‖g p.2‖ * ‖a (p.1-p.2)‖
  have hi : Integrable W ((volume : Measure Plane).prod volume) :=
    hg.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) ha.norm
  calc
    _ ≤ ∫ x, ∫ y, W (x,y) := by
      refine integral_mono (conv_integrable hg ha).norm hi.integral_prod_left ?_
      intro x
      simpa only [conv,W,norm_mul] using
        norm_integral_le_integral_norm (fun y => g y * a (x-y))
    _ = ∫ y, ∫ x, W (x,y) := integral_integral_swap hi
    _ = _ := by
      unfold W
      simp_rw [integral_const_mul, integral_sub_right_eq_self (fun z => ‖a z‖)]
      exact integral_mul_const _ _

/-- The exact high-frequency piece on the exterior of the Minkowski sum. -/
theorem exterior_conv {g a : Plane → ℂ} {R S : ℝ}
    (hg : Integrable g) (ha : Integrable a)
    (hs : ∀ y, g y ≠ 0 → ‖y‖ ≤ R) :
    (∫ x in exterior (R+S), ‖conv g a x‖) ≤
      (∫ y, ‖g y‖) * ∫ z in exterior S, ‖a z‖ := by
  let b := (exterior S).indicator a
  have hb : Integrable b := ha.indicator (exterior_meas S)
  have he : EqOn (conv g a) (conv g b) (exterior (R+S)) := by
    intro x hx
    change R+S ≤ ‖x‖ at hx
    unfold conv
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : g y = 0
    · simp [hy]
    dsimp only
    have hxy' := norm_add_le (x-y) y
    rw [sub_add_cancel] at hxy'
    have hmem : x-y ∈ exterior S := by
      change S ≤ ‖x-y‖
      linarith only [hx,hxy',hs y hy]
    rw [show b (x-y) = a (x-y) from indicator_of_mem hmem _]
  calc
    _ = ∫ x in exterior (R+S), ‖conv g b x‖ :=
      setIntegral_congr_fun (exterior_meas _) (fun x hx => congrArg norm (he hx))
    _ ≤ ∫ x, ‖conv g b x‖ :=
      setIntegral_le_integral (conv_integrable hg hb).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    _ ≤ _ := by
      have h := norm_conv hg hb
      unfold b at h
      simp_rw [norm_indicator_eq_indicator_norm, integral_indicator (exterior_meas S)] at h
      exact h

/-- Trade N - 3 powers of frequency for powers of h on the exterior.
N = 40(m+4) leaves h^(m+1) after paying the symbol derivative loss. -/
theorem gain {δ h : ℝ} (hd : 0 < δ) (hh : 0 < h) (m : ℕ) (x : Plane)
    (hx : x ∈ exterior (δ/h)) :
    let N : ℝ := 40*((m:ℝ)+4)
    h ^ (-(39/40:ℝ)*N) * (1+‖x‖)^(-N) ≤
      δ^(3-N) * h^((m:ℝ)+1) * weightZ x := by
  intro N
  have hx' : δ/h ≤ 1+‖x‖ := le_trans (show δ/h ≤ ‖x‖ from hx) (by linarith)
  have hn : 3-N ≤ 0 := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hd hh) hx' hn
  have he : -N = (3-N) + (-3:ℝ) := by ring
  have he' : -(39/40:ℝ)*N + -(3-N) = (m:ℝ)+1 := by unfold N; ring
  unfold weightZ
  rw [he, Real.rpow_add (by positivity : 0 < 1+‖x‖)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow
    (by positivity : 0 ≤ (1+‖x‖)^(-(3:ℝ)))) (by positivity : 0 ≤ h ^ (-(39/40:ℝ)*N))).trans ?_
  rw [Real.div_rpow hd.le hh.le, div_eq_mul_inv (δ^(3-N)) (h^(3-N)), ← Real.rpow_neg hh.le, ← he',
    Real.rpow_add hh]
  exact le_of_eq (by ring)

/-- The L¹ bound for the cutoff spectrum may lose one power of h.
The resulting constant is independent of h and of the size L of the test. -/
theorem rapid {ε δ h A B L : ℝ} (hd : 0 < δ) (hh : 0 < h) (m : ℕ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L)
    {g a : Plane → ℂ} (hg : Integrable g) (hi : Integrable a)
    (hs : ∀ y, g y ≠ 0 → ‖y‖ ≤ 2*ε/h)
    (hsize : (∫ y, ‖g y‖) ≤ B*h⁻¹*L)
    (hsym : ∀ x, let N : ℝ := 40*((m:ℝ)+4)
      ‖a x‖ ≤ A * h ^ (-(39/40:ℝ)*N) * (1+‖x‖)^(-N)) :
    (∫ x in exterior ((2*ε+δ)/h), ‖conv g a x‖) ≤
      (A * B * δ^(3-40*((m:ℝ)+4)) * massZ) * h^m * L := by
  let N : ℝ := 40*((m:ℝ)+4)
  let C := A * δ^(3-N) * h^((m:ℝ)+1)
  have hc : 0 ≤ C := by unfold C; positivity
  have ham : (∫ x in exterior (δ/h), ‖a x‖) ≤ C * massZ := by
    calc
      _ ≤ ∫ x in exterior (δ/h), C * weightZ x := by
        refine setIntegral_mono_on hi.norm.integrableOn
          (space_integrable.const_mul C).integrableOn (exterior_meas _) ?_
        intro x hx
        have he := hsym x
        dsimp only at he
        rw [mul_assoc] at he
        refine (he.trans (mul_le_mul_of_nonneg_left (gain hd hh m x hx) ha)).trans ?_
        unfold C N
        exact le_of_eq (by ring)
      _ ≤ ∫ x, C * weightZ x :=
        setIntegral_le_integral (space_integrable.const_mul C)
          (Filter.Eventually.of_forall fun x => mul_nonneg hc (by unfold weightZ; positivity))
      _ ≤ C * massZ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (by unfold massZ; linarith) hc
  rw [add_div]
  refine (exterior_conv (S:=δ/h) hg hi hs).trans ?_
  refine (mul_le_mul hsize ham (integral_nonneg fun _ => norm_nonneg _) (by positivity)).trans ?_
  unfold C N
  rw [Real.rpow_add hh,Real.rpow_natCast,Real.rpow_one]
  exact le_of_eq (by field_simp)

#print axioms rapid

#print axioms exterior_meas
#print axioms conv_integrable
#print axioms norm_conv
#print axioms exterior_conv
#print axioms gain
end Helmholtz.P1Tail
end

