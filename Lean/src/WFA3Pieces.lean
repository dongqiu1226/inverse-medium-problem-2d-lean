import Helmholtz.P1S4Leg
import Helmholtz.P1S4PhasePartition

/-! Lemma 4.7. Decompose both phase cutoffs of a localized
spectral kernel. This works pointwise at every time, not just
almost everywhere, by uniqueness of the Fourier row. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Rows Helmholtz.P1S4Test
open scoped Real
namespace Helmholtz.WFA3

structure Pieces (b : Symbol) (d : ℝ) where
  size : ℕ
  center : Fin size → Pair
  part : Fin size → Symbol
  active : ∀ i, center i ∈ tsupport (Function.uncurry b)
  pure : ∀ i, Pure (part i)
  close : ∀ i, near (part i) (center i) d
  total : ∀ x ξ, b x ξ = ∑ i, part i x ξ

variable {b c : Symbol} {d h : ℝ}

theorem pieces_exist (hb : Pure b) (hd : 0 < d) : Nonempty (Pieces b d) := by
  obtain ⟨j,x,e,hx,he,hs,hu⟩ := finite_partition hb.compact.isCompact hd
  let f := fun i (u ξ : Plane) => b u ξ * e i (u,ξ)
  refine ⟨⟨j,x,f,hx,fun i => ⟨hb.smooth.mul (he i), hb.compact.mul_right⟩,?_,?_⟩⟩
  · intro i
    have hi : tsupport (Function.uncurry (f i)) ⊆ Metric.closedBall (x i) d := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro z hz
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (hs i z (right_ne_zero_of_mul (show b z.1 z.2 * e i z ≠ 0 from hz))).le
    exact fun z hz => Metric.mem_closedBall.mp (hi hz)
  · intro u ξ
    unfold f
    rw [← Finset.mul_sum]
    by_cases h : b u ξ = 0
    · rw [h,zero_mul]
    rw [hu (u,ξ) (subset_tsupport _ h),mul_one]

theorem row_sum (hb : Pure b) (B : Pieces b d) (hh : 0 < h) (x : Plane) :
    fixedRow b h x = ∑ i, fixedRow (B.part i) h x := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  suffices ∀ f : State, inner ℂ (fixedRow b h x - ∑ i, fixedRow (B.part i) h x) f = 0 from this _
  intro f
  rw [inner_sub_left,sum_inner,hb.pairs hh,sub_eq_zero]
  have hi (i) : Integrable (fun ξ => value (lift (B.part i)) h x ξ * (𝓕 f : State) ξ) := by
    obtain ⟨_,_,ht⟩ := budget (B.pure i).smooth (B.pure i).compact
    exact ht.integrable hh f x
  have he (i) := (B.pure i).pairs hh x f
  simp_rw [he,series]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [value,lift,B.total,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]

theorem physical_sum (hb : Pure b) (hc : Pure c) (B : Pieces b d) (C : Pieces c d)
    (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (hh : 0 < h) (t : ℝ) (p : Pair) :
    physical m b c χ h t p =
      ∑ ij : Fin B.size × Fin C.size, physical m (B.part ij.1) (C.part ij.2) χ h t p := by
  unfold P1S4Actual.physical P1S4Embed.kernel
  rw [row_sum hb B hh,row_sum hc C hh,map_sum,sum_inner,Fintype.sum_prod_type]
  simp only [inner_sum]

#print axioms pieces_exist
#print axioms row_sum
#print axioms physical_sum
end Helmholtz.WFA3
end
