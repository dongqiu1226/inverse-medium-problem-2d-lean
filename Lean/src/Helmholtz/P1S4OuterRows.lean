import Helmholtz.P1S4ActualRow
import Helmholtz.P1S4Riesz

/-! Lemma 4.4, C. Construct the L² operator of a continuous
compactly supported family of row vectors. No kernel bound is
assumed and all test identities hold on the entire Hilbert space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Embed
open scoped Real
namespace Helmholtz.P1S4Actual

theorem operator_of_rows {u : Plane → State} (hu : Continuous u)
    (hk : HasCompactSupport u) :
    ∃ B : Op, ∀ f : State, ⇑(B f) =ᵐ[volume] fun x => inner ℂ (u x) f := by
  let W := fun (f : State) (x : Plane) => inner ℂ (u x) f
  have hW (f) : MemLp (W f) 2 volume := by
    apply (hu.inner (𝕜:=ℂ) (continuous_const (y:=f))).memLp_of_hasCompactSupport
    change HasCompactSupport ((fun v => inner ℂ v f) ∘ u)
    exact hk.comp_left (inner_zero_left f)
  let T := fun (f : State) => (hW f).toLp (W f)
  have ht (f : State) : ⇑(T f) =ᵐ[volume] W f := (hW f).coeFn_toLp
  let S : State →ₗ[ℂ] State :=
    { toFun := T
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [ht (f+g),ht f,ht g,Lp.coeFn_add (T f) (T g)] with x h₁ h₂ h₃ h₄
        rw [h₁,h₄,Pi.add_apply,h₂,h₃]
        exact inner_add_right _ _ _
      map_smul' := by
        intro z f
        apply Lp.ext
        filter_upwards [ht (z • f),ht f,Lp.coeFn_smul z (T f)] with x h₁ h₂ h₃
        rw [h₁,RingHom.id_apply,h₃,Pi.smul_apply,h₂,smul_eq_mul]
        exact inner_smul_right _ _ _ }
  have hm : MemLp u 2 volume := hu.memLp_of_hasCompactSupport hk
  let V := hm.toLp u
  refine ⟨S.mkContinuous ‖V‖ ?_,ht⟩
  intro f
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ht f,hm.coeFn_toLp] with x hx hy
  change ‖T f x‖ ≤ ‖f‖ * ‖(hm.toLp u) x‖
  rw [hx,hy,mul_comm]
  exact norm_inner_le_norm _ _

variable {b : Symbol} {A R h : ℝ}

theorem packet_zero (hb : Budget (lift b) A R) (hh : 0 < h)
    {p : Plane} (hp : ∀ ξ, b p ξ = 0) : packet hb hh p = 0 := by
  apply (Lp.fourierTransformₗᵢ Plane ℂ).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [packet_value hb hh p] with ξ hξ
  exact hξ.trans (by simp [hp])

theorem packet_compact (hb : Budget (lift b) A R) (hh : 0 < h)
    (hk : HasCompactSupport (Function.uncurry b)) : HasCompactSupport (packet hb hh) := by
  apply HasCompactSupport.of_support_subset_isCompact (hk.isCompact.image continuous_fst)
  intro p hp
  by_contra hn
  apply hp
  apply packet_zero hb hh
  intro ξ
  by_contra hξ
  exact hn ⟨(p,ξ),subset_tsupport (Function.uncurry b) hξ,rfl⟩

theorem cut_exists (hb : Budget (lift b) A R) (hh : 0 < h)
    (hk : HasCompactSupport (Function.uncurry b)) :
    ∃ B : Op, Realization B (packet hb hh) := by
  have hs := P1S4Embed.smooth_row hb.smooth h (div_pos hb.radius hh)
  obtain ⟨B,hB⟩ := operator_of_rows hs.continuous (packet_compact hb hh hk)
  exact ⟨B,hs,hB⟩

#print axioms operator_of_rows
#print axioms packet_zero
#print axioms packet_compact
#print axioms cut_exists
end Helmholtz.P1S4Actual
end
