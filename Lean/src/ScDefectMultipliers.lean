import ScFilterFormula

/-!
Lemma 4.7, lines 1143–1157. Simultaneous construction of
the three actual spatial multipliers q, q^L, q-q^L. The
constants and the real filter are chosen before the medium.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {β b θ q : Plane → ℝ} {D h ε A : ℝ}

theorem inverse_integrable_continuous {f : Plane → ℂ} (hf : Integrable f) :
    Continuous (inverseIntegral f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold ContinuousAt inverseIntegral
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖f ξ‖)
    ?_ ?_ hf.norm ?_
  · filter_upwards with y
    exact (phase_cont y).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards with y
    filter_upwards with ξ
    rw [norm_mul,phase_unit,one_mul]
  filter_upwards with ξ
  have hc : Continuous (fun x ↦ posPhase x ξ * f ξ) := by unfold posPhase; fun_prop
  exact hc.continuousAt

def multiplyLow (θ b q : Plane → ℝ) (h : ℝ) := fun x ↦ θ x * exactLow b q h x

theorem spatial_sub {a b : Plane → ℝ} {P Q : Op}
    (hp : spatial a P) (hq : spatial b Q) :
    spatial (fun x ↦ a x - b x) (P-Q) := by
  intro f
  filter_upwards [hp f,hq f,Lp.coeFn_sub (P f) (Q f)] with x hx hy hz
  rw [ContinuousLinearMap.sub_apply,hz,Pi.sub_apply,hx,hy,Complex.ofReal_sub,sub_mul]

theorem residual_norm {a b : Plane → ℝ} {P Q : Op}
    (hp : spatial a P) (hq : spatial b Q) (hD : 0 ≤ D)
    (h : ∀ x, |a x - b x| ≤ D) :
    ‖P-Q‖ ≤ D := by
  have hs := spatial_sub hp hq
  apply ContinuousLinearMap.opNorm_le_bound _ hD
  intro f
  exact norm_from_symbol (LinearIsometryEquiv.refl ℂ Signal) ((P-Q) f) f
    (m := fun x ↦ ((a x - b x:ℝ):ℂ)) hD (fun x ↦ by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact h x) (hs f)

theorem low_scale (hh : 0 < h) (hu : h ≤ 1) (ha : 0 ≤ A) (hd : 0 ≤ D)
    {x y : ℝ} (hx : |x| ≤ D*(radius h)^2) (hy : |x-y| ≤ A*h^2) :
    |y| ≤ (D+A)*h^(31/16:ℝ) := by
  have h₁ : (radius h)^2 ≤ h^(31/16:ℝ) := by
    rw [show (radius h)^2 = h^((39/40:ℝ)*((2:ℕ):ℝ)) by
      unfold radius; rw [Real.rpow_mul hh.le,Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_ge hh hu (by norm_num)
  have h₂ : h^2 ≤ h^(31/16:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hh hu
      (show (31/16:ℝ) ≤ 2 by norm_num)
  rw [add_mul]
  calc
    _ = |x-(x-y)| := by ring_nf
    _ ≤ |x| + |x-y| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le x 0 (x-y)
    _ ≤ _ := add_le_add (hx.trans (mul_le_mul_of_nonneg_left h₁ hd))
      (hy.trans (mul_le_mul_of_nonneg_left h₂ ha))

def defectCost (b : Plane → ℝ) (D : ℝ) := 3*D*secondMass b


theorem defect_multipliers (inv : InverseL1 physicalFrame) (dil : PlaneDilation)
    (hb : EvenResponse β b) (hβ : flatCut β ε) (ht : plateau θ (3/2) 2)
    (hh : 0 < h) (hu : h ≤ 1) (hr : radius h ≤ 1/2)
    {n : Plane → ℝ} (hn : Coefficient n D) (he : ∀ x, 1 < ‖x‖ → n x = 1)
    {μ : Measure Plane} [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hq : q = smoothDefect μ (radius h) n) (hc : Continuous q) :
    ∃ (Q Q₀ : Op) (v : Signal),
      spatial q Q ∧ spatial (multiplyLow θ b q h) Q₀ ∧
      ‖Q‖ ≤ D*(radius h)^2 ∧ ‖Q₀‖ ≤ (D+defectCost b D)*h^(31/16:ℝ) ∧
      ‖Q-Q₀‖ ≤ defectCost b D*h^2 ∧ (∀ᵐ x : Plane, v x = (q x:ℂ)) ∧
      ∀ x, (multiplyLow θ b q h x:ℂ) =
        (θ x:ℂ)*inverseIntegral (filterSpectrum β h v) x := by
  have hp : 0 ≤ radius h := by unfold radius; positivity
  have hd := hn.cp
  have hs (x : Plane) : |q x| ≤ D*(radius h)^2 := by
    rw [hq]
    exact mollify_sup hμ hn hp x
  have hz (x : Plane) (hx : 3/2 < ‖x‖) : q x = 0 := by
    rw [hq,smoothDefect,mollify_exterior hμ hp he (by linarith),he x (by linarith),sub_self]
  have hθ (x : Plane) : |θ x| ≤ 1 := (abs_of_nonneg (ht.2.1 x).1).le.trans (ht.2.1 x).2
  have hfix (x : Plane) (hx : q x ≠ 0) : θ x = 1 :=
    ht.2.2.2.1 x (le_of_not_gt (fun h ↦ hx (hz x h)))
  have hq' : ∀ x z, |central q x z - q x| ≤ 3*D*‖z‖^2 := by
    rw [hq]
    exact smooth_center hn he μ _
  have ht' (x : Plane) : |q x - multiplyLow θ b q h x| ≤ defectCost b D*h^2 :=
    cut_low_error hb hc (by positivity : 0 ≤ 3*D) hq' hθ hfix h x
  have hcost : 0 ≤ defectCost b D := mul_nonneg (by positivity) (mass_nonnegative _)
  have hm := (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
    (μ := (volume : Measure Plane))
  obtain ⟨_,v,hv⟩ := disk_signal (f := fun x ↦ (q x:ℂ)) hm
    (fun x ↦ by rw [Complex.norm_real,Real.norm_eq_abs]; exact hs x)
    (fun x hx ↦ by rw [hz x hx,Complex.ofReal_zero])
  have hlow := filter_exact inv dil hβ hb hh hc hs hv
  have hs' : Continuous (exactLow b q h) := by
    have hc' := inverse_integrable_continuous (spectrum_l1 hβ hh v)
    exact (Complex.continuous_re.comp hc').congr
      (fun x ↦ by simp only [Function.comp_apply,← hlow,Complex.ofReal_re])
  obtain ⟨Q,hQ,hpQ⟩ := spatial_map hc.measurable (by positivity) hs
  obtain ⟨Q₀,hQ₀,hpQ₀⟩ := spatial_map (ht.1.continuous.mul hs').measurable
    (by positivity : 0 ≤ (D+defectCost b D)*h^(31/16:ℝ))
    (fun x ↦ low_scale hh hu hcost hd.le (hs x) (ht' x))
  refine ⟨Q,Q₀,v,hpQ,hpQ₀,hQ,hQ₀,residual_norm hpQ hpQ₀ (by positivity) ht',hv,?_⟩
  intro x
  rw [multiplyLow,Complex.ofReal_mul,hlow]

#print axioms inverse_integrable_continuous
#print axioms spatial_sub
#print axioms residual_norm
#print axioms low_scale
#print axioms defect_multipliers

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
