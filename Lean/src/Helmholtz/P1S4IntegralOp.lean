import Helmholtz.P1S4OuterRows

/-! Lemma 4.4, C. Existence of the L² operator of a continuous
compact kernel. The action is proved on all L² inputs and can
therefore be applied to the quantization formula as well. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Embed
open scoped Real ComplexConjugate
namespace Helmholtz.P1S4Actual

variable {K : Pair → ℂ}

theorem row_vectors (hc : Continuous K) (hk : HasCompactSupport K) :
    ∃ u : Plane → State, Continuous u ∧ HasCompactSupport u ∧
      ∀ p, ⇑(u p) =ᵐ[volume] fun y => conj (K (p,y)) := by
  obtain ⟨R,hR,hr⟩ := hk.isCompact.isBounded.exists_pos_norm_le
  let H := fun p y : Plane => K (p,y)
  have hH : Continuous (Function.uncurry H) := hc
  let u := P1S4Embed.map hR ∘ P1S4Bundle.bundle (Ball R) H hH
  have he (p) : ⇑(u p) =ᵐ[volume] fun y => conj (K (p,y)) := by
    filter_upwards [image_ae (P1S4Bundle.bundle (Ball R) H hH p)] with y hy
    change P1S4Embed.image (P1S4Bundle.bundle (Ball R) H hH p) y = _
    rw [hy,P1S4Embed.extend]
    by_cases h : y ∈ Ball R
    · rw [dif_pos h]
      rfl
    have hz : K (p,y) = 0 := by
      by_contra hn
      apply h
      rw [Ball,mem_closedBall,dist_zero_right]
      exact (norm_snd_le (p,y)).trans (hr (p,y) (subset_tsupport K hn))
    rw [dif_neg h,hz,map_zero]
  refine ⟨u,(P1S4Embed.map hR).continuous.comp (P1S4Bundle.continuous hH),?_,he⟩
  apply HasCompactSupport.of_support_subset_isCompact (hk.isCompact.image continuous_fst)
  intro p hp
  by_contra hn
  apply hp
  apply Lp.ext
  filter_upwards [he p] with y hy
  have hz : K (p,y) = 0 := by
    by_contra hk
    exact hn ⟨(p,y),subset_tsupport K hk,rfl⟩
  simp [hy,hz]

def All (A : Op) (K : Pair → ℂ) : Prop :=
  ∀ f : State, ∀ᵐ p ∂volume, Integrable (fun y => K (p,y) * f y) ∧
    A f p = ∫ y, K (p,y) * f y

theorem exists_op (hc : Continuous K) (hk : HasCompactSupport K) :
    ∃ A : Op, All A K := by
  obtain ⟨u,hu,hs,he⟩ := row_vectors hc hk
  obtain ⟨A,hA⟩ := operator_of_rows hu hs
  refine ⟨A,?_⟩
  intro f
  filter_upwards [hA f] with p hp
  have hi : (fun y => inner ℂ (u p y) (f y)) =ᵐ[volume] fun y => K (p,y) * f y := by
    filter_upwards [he p] with y hy
    rw [hy,RCLike.inner_apply,starRingEnd_self_apply,mul_comm]
  exact ⟨(L2.integrable_inner (𝕜:=ℂ) (u p) f).congr hi,
    hp.trans ((L2.inner_def _ _).trans (integral_congr_ae hi))⟩

theorem All.represents {A : Op} (ha : All A K) : Represents A K := fun f _ => ha f

#print axioms row_vectors
#print axioms exists_op
#print axioms All.represents
end Helmholtz.P1S4Actual
end
