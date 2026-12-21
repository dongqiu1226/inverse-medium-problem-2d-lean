import Helmholtz.Data
import Helmholtz.P1Angular

/-! Section 6, lines 2281–2295 and 2483–2508, C.
Use unnormalised arc length on the circle, and the project's actual
two-angle L² mismatch on [0,2π)². -/
noncomputable section
open MeasureTheory Set Helmholtz.Data
namespace Helmholtz.Instability.P1HS

abbrev Angle := AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
abbrev arc : Measure Angle := volume
abbrev az : ℝ → Angle := fun t => t

theorem arc_mass : arc.real univ = 2 * Real.pi := by
  rw [Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal (by positivity)]

theorem arc_map : MeasurePreserving az (volume.restrict angles) arc := by
  rw [angles, restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using AddCircle.measurePreserving_mk (2 * Real.pi) 0

theorem pair_map : MeasurePreserving (Prod.map az az) arcPair (arc.prod arc) := by
  have h := arc_map.prod arc_map
  rw [Measure.prod_restrict] at h
  exact h

theorem reverse_preserves : MeasurePreserving (fun x : Angle => x + az Real.pi) arc arc :=
  measurePreserving_add_right arc (az Real.pi)

theorem basis_countable {ι : Type*} (b : HilbertBasis ι ℂ (Waves arc)) : Countable ι := by
  have hden : DenseRange (embed arc) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (μ := arc) (𝕜 := ℂ) (p := 2) (by simp)
  haveI : TopologicalSpace.SeparableSpace (Waves arc) := hden.separableSpace (embed arc).continuous
  let s := fun i => Metric.ball (b i) (1/2)
  have hd : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro v h₁ h₂
    have h := (dist_triangle (b i) v (b j)).trans_lt (add_lt_add
      (show dist (b i) v < 1/2 by rw [dist_comm]; exact h₁) (Metric.mem_ball.mp h₂))
    rw [dist_eq_norm] at h
    have he := norm_sub_sq (𝕜 := ℂ) (b i) (b j)
    rw [b.orthonormal.inner_eq_zero hij, map_zero, b.orthonormal.1, b.orthonormal.1] at he
    nlinarith [norm_nonneg (b i - b j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)

theorem arc_basis : ∃ (w : Set (Waves arc)), Countable w ∧
    Nonempty (HilbertBasis w ℂ (Waves arc)) := by
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ (Waves arc)
  exact ⟨w,basis_countable b,⟨b⟩⟩

theorem pattern_norm (p : Pattern) (G : Kernel Angle)
    (hp : ∀ᵐ z ∂arcPair, p z = G (az z.1) (az z.2)) :
    ‖p‖ ^ 2 = ∫ x, ∫ y, ‖G x y‖^2 ∂arc ∂arc := by
  have h := L2.inner_def (𝕜 := ℂ) p p
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  change (‖p‖ : ℂ)^2 = ∫ z, (‖p z‖ : ℂ)^2 ∂arcPair at h
  simp_rw [← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal] at h
  let f := fun z : Angle × Angle => ‖G z.1 z.2‖^2
  have hf : Continuous f := (G.continuous_uncurry_of_continuous.norm.pow 2)
  have hi : Integrable f (arc.prod arc) :=
    hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  calc
    _ = ∫ z, ‖p z‖^2 ∂arcPair := Complex.ofReal_injective h
    _ = ∫ z, f (Prod.map az az z) ∂arcPair := by
      apply integral_congr_ae
      filter_upwards [hp] with z hz
      rw [hz]
      rfl
    _ = ∫ z, f z ∂arc.prod arc := by
      rw [← pair_map.map_eq, integral_map pair_map.measurable.aemeasurable hf.aestronglyMeasurable]
    _ = _ := integral_prod f hi

theorem mismatch_hs {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Waves arc))
    (F : Forward) (m n : Medium) (k : ℝ) (A B : Kernel Angle)
    (hm : ∀ᵐ z ∂arcPair, F m k z = A (az z.1) (az z.2))
    (hn : ∀ᵐ z ∂arcPair, F n k z = B (az z.1) (az z.2)) :
    mismatch F m n k = ‖kernelMap arc b A - kernelMap arc b B‖ := by
  rw [← map_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine (pattern_norm (F m k - F n k) (A-B) ?_).trans (kernel_energy arc b (A-B)).symm
  filter_upwards [hm,hn,Lp.coeFn_sub (F m k) (F n k)] with z hx hy hz
  rw [hz, Pi.sub_apply, hx, hy]
  rfl

#print axioms arc_mass
#print axioms arc_map
#print axioms pair_map
#print axioms reverse_preserves
#print axioms basis_countable
#print axioms arc_basis
#print axioms pattern_norm
#print axioms mismatch_hs
end Helmholtz.Instability.P1HS

