import ChartModel21
import ChartLocal21
import CommonDiskAction

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ}
set_option maxHeartbeats 2000000



variable (A : Op ℂ LocalOp) (p : Transfer ν M a D f) (S : SphereChart (Waves ν)) (k : ℕ → ℝ)

/-- Choose the input mask after the gap is specified. -/
theorem masked (hA : ZeroEstimate A) (hp : ∀ n, 0 < scale k n)
    (hz : Tendsto (scale k) atTop (𝓝 0)) {L : Set PhasePt} (hl : IsCompact L)
    (hdL : L ⊆ phaseOpen M D) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Q, (calculus A p S k).admissible Q ∧
      (∀ n (v : Waves ν), (∀ᵐ y ∂ν, y ∈ f '' Metric.cthickening ρ (Prod.fst '' L) → v y = 0) →
        Q n v = 0) ∧ L ⊆ (calculus A p S k).core Q := by
  let U := Metric.thickening ρ (Prod.fst '' L)
  have ho : IsOpen U := Metric.isOpen_thickening
  have hl' : L ⊆ phaseOpen M D ∩ Prod.fst ⁻¹' U :=
    fun x hx => ⟨hdL hx,Metric.self_subset_thickening hρ _ (mem_image_of_mem _ hx)⟩
  obtain ⟨q,hq,hc,hsub,hq₁⟩ := plateau hl
    ((phase_open p.bg p.round.region).inter (ho.preimage continuous_fst)) hl'
  have hd := hsub.trans inter_subset_left
  obtain ⟨φ,hφ,hcφ,hφU,he⟩ := base_plateau (hc.isCompact.image continuous_fst)
    (p.round.region.inter ho) (by rintro _ ⟨x,hx,rfl⟩; exact ⟨(hd hx).1,(hsub hx).2⟩)
  have hdφ : tsupport φ ⊆ D := hφU.trans inter_subset_left
  let s : Sym := fun _ => (q,0)
  have hv (n x) : valueAt s n x = (q x : ℂ) := by simp [s,valueAt]
  have hs : Supported M D φ s (tsupport q) := by
    refine ⟨hφ,hcφ,hdφ,hc.isCompact,hd,fun x hx => he _ ⟨x,hx,rfl⟩,
      smooth_sequence hq hc,smooth_sequence (a:=(0 : Slice ℂ)) contDiff_const
        (HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)),?_⟩
    intro n x hx
    rw [hv,image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero]
  let Q := packed A p k φ s
  have hr : SmoothingError S k (Q - packed A p k φ s) := by
    change SmoothingError S k (Q-Q)
    rw [sub_self]
    constructor
    · exact fun d => ⟨0,Eventually.of_forall fun n => by simp⟩
    exact fun l d => ⟨0,fun n i j x _ y _ => by simp⟩
  refine ⟨Q,⟨?_,s,φ,_,hs,hr⟩,?_,?_⟩
  · obtain ⟨C,hC⟩ := hA _ hp hz _ (smooth_sequence hq hc)
    let B := p.lift.comp (spatial φ)
    let J := (spatial φ).comp p.read
    refine ⟨0,‖B‖ * (|C| * ‖J‖),by positivity,?_⟩
    filter_upwards [hC] with n hn
    simp only [Q,packed,s,map_zero,smul_zero,add_zero,pow_zero,inv_one,mul_one]
    exact (B.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (((realOp A (scale k n) q).opNorm_comp_le J).trans
        (mul_le_mul_of_nonneg_right (hn.trans (le_abs_self _)) (norm_nonneg _))) (norm_nonneg _))
  · intro n v hv
    have lifted : p.lift (spatial φ (p.read v)) = 0 := by
      change baseCut p φ n v = 0
      apply Lp.ext
      filter_upwards [p.baseCut_ae φ n v,hv,Lp.coeFn_zero ℂ 2 ν] with y hy hy' h0
      rw [hy,h0,Pi.zero_apply]
      by_cases h : y ∈ f '' D
      · rw [indicator_of_mem h]
        by_cases hm : coordinates (p.inv y) ∈ tsupport φ
        · have hu : coordinates (p.inv y) ∈ U := (hφU hm).2
          have heq : f (coordinates (p.inv y)) = y := (p.inverse_at_image h).2
          rw [hy' ⟨_,Metric.thickening_subset_cthickening _ _ hu,heq⟩,mul_zero]
        rw [image_eq_zero_of_notMem_tsupport hm,Complex.ofReal_zero,zero_mul]
      exact indicator_of_notMem h _
    have zero : spatial φ (p.read v) = 0 := by
      have recov := p.recovery (spatial φ (p.read v))
      rw [lifted,map_zero] at recov
      apply Lp.ext
      filter_upwards [recov,pointwise_ae area (value φ) (p.read v),Lp.coeFn_zero ℂ 2 area]
        with z hz hz' h0
      by_cases h : coordinates z ∈ D
      · exact (hz h).symm
      have hφz : φ (coordinates z) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => h (hdφ hm))
      change pointwise area (value φ) (p.read v) z = _
      rw [hz',h0]
      change (φ (coordinates z):ℂ) * _ = 0
      rw [hφz,Complex.ofReal_zero,zero_mul]
    simp only [Q,packed,comp_apply,zero,map_zero]
  intro x hx
  have hx := hq₁ x hx
  obtain ⟨V,hV,ho,hx'⟩ := mem_nhds_iff.mp hx
  exact ⟨s,⟨φ,_,hs,hr⟩,V,ho,hx',Eventually.of_forall fun n y hy =>
    (hv n y).trans (by rw [show q y = 1 from hV hy,Complex.ofReal_one])⟩




theorem gap_of_products (hA : ZeroEstimate A) (hp : ∀ n, 0 < scale k n)
    (hz : Tendsto (scale k) atTop (𝓝 0))
    (sym : ChartSymbols M D k (calculus A p S k))
    (off : ∀ Q B, (calculus A p S k).admissible Q → (calculus A p S k).admissible B →
      (calculus A p S k).support Q ⊆ (calculus A p S k).core B →
      SmoothingError S k (restricted Q B)) :
    SpatialTail f k (calculus A p S k) := by
  intro Q hQ ρ hρ j
  obtain ⟨B,hB,kill,core⟩ := masked A p S k hA hp hz (sym.compact Q hQ)
    (confined A p S k Q hQ) hρ
  obtain ⟨C,hC⟩ := (off Q B hQ hB core).1 j
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [hC] with n hn
  intro v hv
  have he : restricted Q B n v = Q n v := by
    simp only [restricted,comp_apply,sub_apply,id_apply,kill n v hv,sub_zero]
  rw [← he]
  exact ((restricted Q B n).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (hn.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hp n).le _))) (norm_nonneg _))

#print axioms gap_of_products
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
