import WFC1FinishConjugation
import HourFTargets

/-! Locality of an order-zero operator. The input is the disjoint
microsupport composition rule with a spatial multiplier. We choose a
single multiplier on the compact base projection, then bound the two
terms in different orders. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere

variable {ν : Measure Triple} {M : Model ℂ} {«λ₀» : ℝ} {f : ℂ → Triple}
    {D U K : Set ℂ} {k : ℕ → ℝ} {Ψ : MicrolocalClass (Waves ν)}

theorem base_plateau (hc : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝 x, φ z = 1 := by
  let e : ℂ → PhasePt := fun z => (z,0)
  have he : ContDiff ℝ ∞ e := contDiff_id.prodMk contDiff_const
  obtain ⟨q,hq,hc',hs',h1⟩ := plateau (hc.image he.continuous)
    (ho.preimage (continuous_fst : Continuous (Prod.fst : PhasePt → ℂ)))
    (by rintro _ ⟨z,hz,rfl⟩; exact hs hz)
  let φ : C(ℂ,ℝ) := ⟨q ∘ e,hq.continuous.comp he.continuous⟩
  have hh : tsupport φ ⊆ e ⁻¹' tsupport q := by
    apply closure_minimal _ ((isClosed_tsupport q).preimage he.continuous)
    exact fun z hz => subset_tsupport q (show q (e z) ≠ 0 from hz)
  refine ⟨φ,hq.comp he,?_,fun _ h => hs' (hh h),?_⟩
  · exact (hc'.isCompact.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
      (fun z hz => ⟨e z,hh hz,rfl⟩)
  intro z hz
  exact he.continuous.continuousAt.eventually (h1 (e z) ⟨z,hz,rfl⟩)

def baseCut (p : Transfer ν M «λ₀» D f) (φ : C(ℂ,ℝ)) : Family (Waves ν) :=
  fun _ => p.lift.comp ((spatial φ).comp p.read)

/-- [Z], Chapters 4 and 8. Right multiplication by a spatial cutoff
which is identically one near the base projection of the microsupport. -/
def RightCut (p : Transfer ν M «λ₀» D f) (k : ℕ → ℝ) (Ψ : MicrolocalClass (Waves ν)) :=
  ∀ Q, Ψ.admissible Q → ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ D → (∀ x ∈ Ψ.support Q, ∀ᶠ z in 𝓝 x.1, φ z = 1) →
      Negligible (scale k) (restricted Q (baseCut p φ))

theorem locality (p : Transfer ν M «λ₀» D f) (ht : ∀ n, 0 < scale k n)
    (a : ChartSymbols M D k Ψ) (h : RightCut p k Ψ) : LocalityLaw D k p.read Ψ := by
  intro V ho hD Q had hs w hw hr
  obtain ⟨φ,hφ,hc,hsub,he⟩ := base_plateau ((a.compact _ had).image continuous_fst)
    ho (by rintro _ ⟨x,hx,rfl⟩; exact hs x hx)
  have h₁ := negligible_apply ht (h Q had φ hφ hc (hsub.trans hD)
    (fun x hx => he _ ⟨x,hx,rfl⟩)) hw
  have h₂ : Negligible (scale k) (fun n => baseCut p φ n (w n)) :=
    rapid_product ht (mod_const _ p.lift) (hr φ hφ hc hsub)
      (fun _ => p.lift.le_opNorm _)
  have h₃ : Negligible (scale k) (fun n => Q n (baseCut p φ n (w n))) :=
    rapid_product ht (a.bounded _ had) h₂ (fun n => (Q n).le_opNorm _)
  simpa only [restricted,comp_apply,sub_apply,id_apply,map_sub,sub_add_cancel] using h₁.add h₃

#print axioms locality
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
