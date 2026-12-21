import P1S5FlightArea

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
The space of boundary tests admitting an incoming adjoint is a
submodule. It is dense as soon as it contains compactly supported
smooth functions on the open square. This avoids identifying the
full operator domain of the tangential derivative.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1450000
abbrev ArcPair := ℝ × ℝ
variable {b : ℝ} {G : Test 1 → OutData b} {J : Contrast → InData b}

def openSquare (b : ℝ) : Set ArcPair :=
  Ioo 0 (2*Real.pi*b) ×ˢ Ioo 0 (2*Real.pi*b)

theorem boundary_open (b : ℝ) : boundaryMeasure b = volume.restrict (openSquare b) := by
  let L := 2*Real.pi*b
  change ((volume : Measure ℝ).prod volume).restrict (Ico 0 L ×ˢ Ico 0 L) =
    ((volume : Measure ℝ).prod volume).restrict (Ioo 0 L ×ˢ Ioo 0 L)
  rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Ico]

theorem boundary_finite (b : ℝ) : IsFiniteMeasure (boundaryMeasure b) := by
  rw [boundary_open]
  exact isFiniteMeasure_restrict.mpr
    (lt_of_le_of_lt (measure_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne

def adjointTests (G : Test 1 → OutData b) (J : Contrast → InData b) :
    Submodule ℝ (OutData b) where
  carrier := {g | ∃ h : InData b, ∀ i : Test 1, inner ℝ (G i) g = inner ℝ (J i.val) h}
  zero_mem' := ⟨0,fun i => by simp⟩
  add_mem' := by
    rintro g k ⟨h,hh⟩ ⟨l,hl⟩
    exact ⟨h+l,fun i => by rw [inner_add_right,inner_add_right,hh,hl]⟩
  smul_mem' := by
    rintro c g ⟨h,hh⟩
    exact ⟨c • h,fun i => by rw [real_inner_smul_right,real_inner_smul_right,hh]⟩

theorem dense_of_interior
    (h : ∀ f : ArcPair → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ openSquare b → ∃ g ∈ adjointTests G J, (g : ArcPair → ℝ) =ᵐ[boundaryMeasure b] f) :
    Dense (adjointTests G J : Set (OutData b)) := by
  let : IsFiniteMeasure (boundaryMeasure b) := boundary_finite b
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff,
    Submodule.orthogonal_closure,Submodule.eq_bot_iff]
  intro v hv
  have ho : IsOpen (openSquare b) := isOpen_Ioo.prod isOpen_Ioo
  have hL := ((Lp.memLp v).integrable (by norm_num)).locallyIntegrable.locallyIntegrableOn (openSquare b)
  have he : ∀ᵐ x ∂boundaryMeasure b, x ∈ openSquare b → v x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hL
    intro f hf hk hs
    obtain ⟨g,hg,he⟩ := h f hf hk hs
    have hh := (Submodule.mem_orthogonal _ _).mp hv g hg
    rw [L2.inner_def] at hh
    refine Eq.trans ?_ hh
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [smul_eq_mul,Real.inner_apply,hx,mul_comm]
  have ha : ∀ᵐ x ∂boundaryMeasure b, x ∈ openSquare b := by
    rw [boundary_open]
    exact ae_restrict_mem ho.measurableSet
  apply Lp.ext
  filter_upwards [he,ha,Lp.coeFn_zero ℝ 2 (boundaryMeasure b)] with x hx hy hz
  rw [hx hy,hz]
  rfl

#print axioms boundary_open
#print axioms boundary_finite
#print axioms dense_of_interior
end Helmholtz.Interfaces.RayForms
end
