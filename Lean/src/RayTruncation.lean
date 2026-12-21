import RayGeometric

/-!
Lemma 5.7. No a priori integrability of the singular kernel is needed.
Truncate its modulus before changing variables. Only measurability,
the optical area formula and bounds on the flight time and reciprocal
index enter the row estimate, even at conjugacy-free diagonal points.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Real

def cap (f : Plane → ℝ) (k : ℕ) (y : Plane) := min (f y) k

theorem cap_mem {f : Plane → ℝ} (hm : Measurable f) (hp : ∀ y, 0 ≤ f y) (k : ℕ) :
    Integrable (cap f k) area := by
  have hmeas : Measurable (cap f k) := hm.min measurable_const
  have hD : volume D < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0:Plane) 1).measure_lt_top
  have hI : IntegrableOn (fun _ : Plane => (k:ℝ)) D volume := integrableOn_const hD.ne
  refine hI.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,cap,abs_of_nonneg (le_min (hp y) (Nat.cast_nonneg _))]
  exact min_le_right _ _

theorem uncap {f : Plane → ℝ} (hm : Measurable f) (hp : ∀ y, 0 ≤ f y)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ k, (∫ y, cap f k y ∂area) ≤ B) :
    Integrable f area ∧ (∫ y, f y ∂area) ≤ B := by
  let G := fun k : ℕ => fun y => ENNReal.ofReal (cap f k y)
  have mg (k : ℕ) : Measurable (G k) :=
    (hm.min measurable_const).ennreal_ofReal
  have mono : Monotone G := by
    intro k l hkl y
    exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hkl))
  have eq : (fun y => ENNReal.ofReal (f y)) = fun y => ⨆ k, G k y := by
    funext y
    apply le_antisymm
    · obtain ⟨k,hk⟩ := exists_nat_ge (f y)
      exact le_iSup_of_le k (by simp [G,cap,hk])
    · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have bound : (∫⁻ y, ENNReal.ofReal (f y) ∂area) ≤ ENNReal.ofReal B := by
    rw [eq,lintegral_iSup mg mono]
    refine iSup_le fun k => ?_
    have hp' : 0 ≤ᵐ[area] cap f k :=
      Filter.Eventually.of_forall fun y => le_min (hp y) (Nat.cast_nonneg _)
    change (∫⁻ y, ENNReal.ofReal (cap f k y) ∂area) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (cap_mem hm hp k) hp']
    exact ENNReal.ofReal_le_ofReal (h k)
  have hfp : 0 ≤ᵐ[area] f := Filter.Eventually.of_forall hp
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hfp).mp
    (lt_of_le_of_lt bound ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi hfp] at bound
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hb).mp bound⟩

/-- The polar density j cancels before the time integral is estimated,
uniformly in the truncation height. Division is total on the diagonal. -/
theorem cap_density {n : Medium} {M : ℝ} (hm : 0 ≤ M)
    (hn : ∀ y ∈ D, (n.n y)⁻¹ ≤ M) (j : Kernel) (x : Plane) (k : ℕ) (y : Plane) :
    ‖(D.indicator (cap (fun z => |normal j x z|) k) y / n.n y) * j x y‖ ≤ 2*M := by
  by_cases hy : y ∈ D
  · rw [indicator_of_mem hy,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (n.pos y),
      cap,abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg _))]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _)
      (n.pos y).le) (abs_nonneg _)).trans ?_
    by_cases hj : j x y = 0
    · simp [hj,hm]
    rw [normal,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ = 2 * (n.n y)⁻¹ := by field_simp [abs_ne_zero.mpr hj,(n.pos y).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hn y hy) (by norm_num)
  · rw [indicator_of_notMem hy,zero_div,zero_mul,norm_zero]
    positivity

def rowConstant (M T : ℝ) :=
  2*M * volume.real (Ioc (0:ℝ) T) * volume.real (Ioc (0:ℝ) (2*π))

theorem rowConstant_nonneg {M : ℝ} (hm : 0 ≤ M) (T : ℝ) : 0 ≤ rowConstant M T := by
  unfold rowConstant
  positivity

theorem polar_rows {n : Medium} {u : Rays} {τ : ExitTimes} {Q : Entry} {P : Center}
    {j : Kernel} (hl : PolarLaw n u τ Q P j)
    (hj : Measurable (Function.uncurry j)) (hp : Through n τ Q P)
    {M T : ℝ} (hm : 0 ≤ M) (hn : ∀ y ∈ D, (n.n y)⁻¹ ≤ M)
    (ht : ∀ᵐ x ∂area, ∀ᵐ θ ∂circle, τ n (Q x θ) ≤ T) :
    Rows (normal j) (rowConstant M T) := by
  filter_upwards [hl,hp,ht] with x hx hp' ht'
  have hmj : Measurable (j x) := hj.comp (measurable_const.prodMk measurable_id)
  let f := fun y => |normal j x y|
  have hf : Measurable f := (measurable_const.div hmj).abs
  have hf₀ : ∀ y, 0 ≤ f y := fun _ => abs_nonneg _
  suffices hcap : ∀ k, (∫ y, cap f k y ∂area) ≤ rowConstant M T by
    obtain ⟨hi,hb⟩ := uncap hf hf₀ (rowConstant_nonneg hm T) hcap
    refine ⟨hi.mono' (measurable_const.div hmj).aestronglyMeasurable ?_,hb⟩
    filter_upwards with y
    exact (Real.norm_eq_abs _).le
  intro k
  let g := fun y => D.indicator (cap f k) y / n.n y
  have hg : Measurable g :=
    ((hf.min measurable_const).indicator measurableSet_ball).div n.cont.measurable
  have hg₀ (y : Plane) (hy : 1 ≤ ‖y‖) : g y = 0 := by
    have hy' : y ∉ D := by simpa [D,mem_ball] using hy
    simp [g,hy']
  have he : (fun y => g y * n.n y) = D.indicator (cap f k) := by
    funext y
    exact div_mul_cancel₀ _ (n.pos y).ne'
  have hgi : Integrable (fun y => g y * n.n y) volume := by
    rw [he,integrable_indicator_iff measurableSet_ball]
    exact cap_mem hf hf₀ k
  obtain ⟨_,heq⟩ := (hx true).2 g hg hg₀ hgi
  rw [he,integral_indicator measurableSet_ball] at heq
  rw [← heq]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const_ae
    (measure_Ioc_lt_top (μ := volume)) ?_
  filter_upwards [hp',ht'] with θ hθ htθ
  have hs : Ioc 0 (duration n τ Q P x θ true) ⊆ Ioc (0:ℝ) T :=
    Ioc_subset_Ioc_right ((sub_le_self _ hθ.1).trans htθ)
  refine (norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume))
    (fun t _ => cap_density hm hn j x k (point n u Q P x θ true t))).trans ?_
  exact mul_le_mul_of_nonneg_left (measureReal_mono hs (measure_Ioc_lt_top (μ := volume)).ne) (by positivity)

#print axioms cap_mem
#print axioms uncap
#print axioms cap_density
#print axioms rowConstant_nonneg
#print axioms polar_rows
end Helmholtz.Interfaces.RayForms
end
