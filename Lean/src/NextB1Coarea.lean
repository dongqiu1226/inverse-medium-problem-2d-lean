import NextB1Radius

/-! A polar chart on an open disk. The Jacobian for ordinary planar
volume is j/n. Multiplication by the optical density must occur at
the *image* point. The source may be merely integrable and can use
any smaller support radius, including the full survey radius. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open scoped Real ENNReal Topology ContDiff
set_option maxHeartbeats 2000000

abbrev Fan := ℝ × ℝ
abbrev rayVolume : Measure Fan := circle.prod volume
def raysTo (d : ℝ → ℝ) : Set Fan := {p | p.2 ∈ Ioc 0 (d p.1)}
def density (n : Medium) (Y : Fan → Plane) (j : Plane → ℝ) (p : Fan) : ℝ :=
  j (Y p) / n.n (Y p)

structure Coarea (b : ℝ) (n : Medium) (Y : Fan → Plane) (d : ℝ → ℝ)
    (j : Plane → ℝ) : Prop where
  times : Measurable d
  geo : Measurable Y
  jac : Measurable j
  positive : ∀ᵐ p ∂rayVolume.restrict (raysTo d), 0 < j (Y p)
  change : Measure.map Y ((rayVolume.restrict (raysTo d)).withDensity
    (fun p => ENNReal.ofReal (density n Y j p))) = diskArea b

variable {d : ℝ → ℝ} {b r : ℝ} {n : Medium} {Y : Fan → Plane} {j : Plane → ℝ}

theorem domain_measurable (hd : Measurable d) : MeasurableSet (raysTo d) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hd.comp measurable_fst))

theorem Coarea.nonzero (C : Coarea b n Y d j) :
    ∀ᵐ θ ∂circle, ∀ᵐ t ∂(volume.restrict (Ioc 0 (d θ))), j (Y (θ,t)) ≠ 0 := by
  have he := (ae_restrict_iff' (domain_measurable C.times)).mp C.positive
  filter_upwards [Measure.ae_ae_of_ae_prod he] with θ hθ
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hθ] with t ht hmem
  exact (ht hmem).ne'

theorem Coarea.image (C : Coarea b n Y d j) (hr : r ≤ b) (f : Plane → ℝ)
    (hf : Measurable f) (hs : ∀ y, r ≤ ‖y‖ → f y = 0)
    (hi : Integrable (fun y => f y * n.n y) volume) :
    IntegrableOn (fun p => f (Y p) * j (Y p)) (raysTo d) rayVolume ∧
      (∫ p in raysTo d, f (Y p) * j (Y p) ∂rayVolume) = ∫ y, f y * n.n y := by
  let g := fun y => f y * n.n y
  let F := fun p => ENNReal.ofReal (density n Y j p)
  let μ := rayVolume.restrict (raysTo d)
  have hm : Measurable g := hf.mul n.cont.measurable
  have hw : Measurable F :=
    ((C.jac.comp C.geo).div (n.cont.measurable.comp C.geo)).ennreal_ofReal
  have htop : ∀ᵐ p ∂μ, F p < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : (fun p => (F p).toReal • (g ∘ Y) p) =ᵐ[μ] fun p => f (Y p) * j (Y p) := by
    filter_upwards [C.positive] with p hp
    simp only [F,density,ENNReal.toReal_ofReal (div_pos hp (n.pos _)).le,smul_eq_mul,
      Function.comp_apply,g]
    field_simp [(n.pos (Y p)).ne'] <;> ring
  have hmap : Measure.map Y (μ.withDensity F) = diskArea b := C.change
  have hg : Integrable g (diskArea b) := hi.integrableOn
  have hgi : Integrable (g ∘ Y) (μ.withDensity F) := by
    rw [← integrable_map_measure hm.aestronglyMeasurable C.geo.aemeasurable,hmap]
    exact hg
  refine ⟨((integrable_withDensity_iff_integrable_smul' hw htop).mp hgi).congr heq,?_⟩
  have hout : ∀ y ∉ ball (0:Plane) b, g y = 0 := by
    intro y hy
    have hy' : b ≤ ‖y‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr hy)
    simp [g,hs _ (hr.trans hy')]
  change (∫ p, f (Y p) * j (Y p) ∂μ) = ∫ y, g y
  rw [integral_congr_ae heq.symm,← integral_withDensity_eq_integral_toReal_smul hw htop,
    Function.comp_def,← integral_map C.geo.aemeasurable hm.aestronglyMeasurable,hmap]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hout

theorem Coarea.formula (C : Coarea b n Y d j) (hr : r ≤ b) (f : Plane → ℝ)
    (hf : Measurable f) (hs : ∀ y, r ≤ ‖y‖ → f y = 0)
    (hi : Integrable (fun y => f y * n.n y) volume) :
    let H := fun θ => ∫ t in Ioc 0 (d θ), f (Y (θ,t)) * j (Y (θ,t))
    Integrable H circle ∧ (∫ θ, H θ ∂circle) = ∫ y, f y * n.n y := by
  let u := fun p => f (Y p) * j (Y p)
  let U := (raysTo d).indicator u
  obtain ⟨hi',he⟩ := C.image hr f hf hs hi
  have hv : Integrable U rayVolume := (integrable_indicator_iff (domain_measurable C.times)).mpr hi'
  have hrow (θ : ℝ) : (∫ t, U (θ,t)) = ∫ t in Ioc 0 (d θ), f (Y (θ,t)) * j (Y (θ,t)) := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    simp only [U,u,raysTo,indicator,mem_setOf_eq]
  dsimp only
  simp_rw [← hrow]
  refine ⟨hv.integral_prod_left,?_⟩
  rw [← integral_prod _ hv]
  unfold U
  rw [integral_indicator (domain_measurable C.times)]
  exact he

#print axioms Coarea.formula
end Helmholtz.Simple.Upper.Incoming.Boundary
end
