import WFC1FinishAtlas

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {«λ₀» : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {Ψ : MicrolocalClass (Waves ν)}

namespace Transfer
variable (p q : Transfer ν M «λ₀» D f)

theorem inverse_at_image {y : Triple} (hy : y ∈ f '' D) :
    p.inv y ∈ patch D ∧ place f (p.inv y) = y := by
  obtain ⟨z,hz,rfl⟩ := hy
  let x : Disk := ⟨z,Metric.closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 4) (p.small hz)⟩
  have hx : x ∈ patch D := hz
  change p.inv (place f x) ∈ patch D ∧ place f (p.inv (place f x)) = place f x
  rw [p.cancel x hx]
  exact ⟨hx,rfl⟩

theorem equal_read : p.read = q.read := by
  ext1 u
  exact Lp.ext ((p.read_ae u).trans (q.read_ae u).symm)

theorem equal_lift : p.lift = q.lift := by
  ext1 u
  apply Lp.ext
  refine (p.lift_ae u).trans (EventuallyEq.trans ?_ (q.lift_ae u).symm)
  filter_upwards with y
  by_cases hy : y ∈ f '' D
  · obtain ⟨hx,he⟩ := p.inverse_at_image hy
    have h := q.cancel _ hx
    rw [he] at h
    rw [indicator_of_mem hy,indicator_of_mem hy,Function.comp_apply,Function.comp_apply,h]
  rw [indicator_of_notMem hy,indicator_of_notMem hy]

/-- The cut on the sphere really is multiplication, including the
zero extension outside the patch. Both exceptional sets are transported. -/
theorem baseCut_ae (φ : C(ℂ,ℝ)) (n : ℕ) (u : Waves ν) :
    ⇑(baseCut p φ n u) =ᵐ[ν]
      (f '' D).indicator (fun y => (φ (coordinates (p.inv y)):ℂ) * u y) := by
  let a := (patch D).indicator (u ∘ place f)
  have ha : Measurable a :=
    ((Lp.stronglyMeasurable u).measurable.comp p.position).indicator (patch_meas p.round)
  have he : ⇑(spatial φ (p.read u)) =ᵐ[area] fun x => value φ x * a x := by
    filter_upwards [pointwise_ae area (value φ) (p.read u),p.read_ae u] with x hx h
    unfold spatial
    rw [hx,h]
  have h := p.send_null (Lp.stronglyMeasurable _).measurable ((value φ).measurable.mul ha) he
  refine (p.lift_ae (spatial φ (p.read u))).trans ?_
  filter_upwards [h] with y hy
  by_cases hm : y ∈ f '' D
  · obtain ⟨hx,heq⟩ := p.inverse_at_image hm
    rw [indicator_of_mem hm,indicator_of_mem hm,Function.comp_apply,hy hm]
    unfold a
    rw [Pi.mul_apply,indicator_of_mem hx,Function.comp_apply,heq]
    <;> rfl
  rw [indicator_of_notMem hm,indicator_of_notMem hm]

theorem same_cuts (h : RightCut p k Ψ) (o : OutputCut p k Ψ) :
    RightCut q k Ψ ∧ OutputCut q k Ψ := by
  constructor
  · unfold RightCut baseCut at h ⊢
    rw [p.equal_read q,p.equal_lift q] at h
    exact h
  constructor
  · simpa only [p.equal_read q] using o.compact
  · simpa only [p.equal_read q] using o.complement
end Transfer

/-- For an arbitrary round chart it suffices to perform the calculus
with the particular measurable inverse supplied by the area formula. -/
theorem standard_from_area {S : SphereChart (Waves ν)} (law : AreaFormula ν)
    (h : ∀ {M : Model ℂ} {D : Set ℂ} {a : ℝ} {f : ℂ → Triple}
      (bg : M.Background) (hd : D ⊆ Metric.closedBall (0:ℂ) 2) (r : IsRound M a D f),
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) →
        StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        let p := Classical.choice (transfer law bg hd r)
        ∃ Ψ : MicrolocalClass (Waves ν), ChartSymbols M D k Ψ ∧
          FunctionalSymbol S M a k Ψ ∧ EllipticInverse S a k Ψ ∧
          RightCut p k Ψ ∧ OutputCut p k Ψ ∧ SupportProducts S k Ψ ∧
          Conjugation S M a D Ψ) : StandardChart S := by
  intro M D a f q k hk hs hz
  obtain ⟨Ψ,s,c,e,r,o,b,t⟩ := h q.bg q.small q.round k hk hs hz
  obtain ⟨r',o'⟩ := Transfer.same_cuts _ q r o
  exact ⟨Ψ,s,c,e,r',o',b,t⟩
#print axioms standard_from_area
#print axioms Transfer.baseCut_ae
#print axioms Transfer.same_cuts
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end

