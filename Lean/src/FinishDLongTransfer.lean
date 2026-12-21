import FinishDLongWindow

/-! Move the two estimates through the Stone remainder. The Schur
bound controls its operator norm. Composing with the common input
multiplier costs at most one more copy of that error. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set MeasureTheory Filter LongChain
open scoped Topology Real
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Concentration.Shortening.Rounding (Fn)

variable {f : Fn} {γ h C D : ℝ} {k n : ℕ} {A B P : Op} {F G : SpatialKernel}

theorem LongEstimate.lower (H : LongEstimate f γ h C n P A F)
    (hh : 0 < h) (hu : h ≤ 1) (hkn : k ≤ n) :
    LongEstimate f γ h C k P A F := by
  have hp := pow_le_pow_of_le_one hh.le hu hkn
  exact ⟨H.action,H.measurable,H.support,H.bounded,
    fun x y he => (H.ordered x y he).trans hp,H.annular.trans hp⟩

def diskTwo := Metric.closedBall (0:Plane) 2
def schurSize := area diskTwo + 1

theorem schur_size : 1 ≤ schurSize :=
  le_add_of_nonneg_left (show 0 ≤ area diskTwo from ENNReal.toReal_nonneg)

theorem small_schur :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h ≤ 1 ∧ (1+2*schurSize)*h ≤ 1 := by
  have hp : 0 < 1 + 2*schurSize := by linarith [schur_size]
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (inv_pos.mpr hp))] with h hh hu
  have hpos : 0 < h := hh
  have he : (1+2*schurSize)*h ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hp,one_div]
    exact (show h < (1+2*schurSize)⁻¹ from hu).le
  exact ⟨hpos,(le_mul_of_one_le_left hpos.le (show 1 ≤ 1+2*schurSize by linarith [schur_size])).trans he,he⟩

theorem LongEstimate.transfer (H : LongEstimate f γ h C (k+1) P A F)
    (hh : 0 < h) (hu : h ≤ 1) (hs : (1+2*schurSize)*h ≤ 1)
    (hn : ‖P‖ ≤ 1) (hc : C+1 ≤ D)
    (hb : kernelAction B G) (hm : Measurable (Function.uncurry G))
    (hz : ∀ x y, 2 < ‖x‖ ∨ 2 < ‖y‖ → G x y = 0)
    (he : ∀ x y, ‖G x y-F x y‖ ≤ h^(k+1)) :
    LongEstimate f γ h D k P B G := by
  have hd : IsCompact diskTwo := isCompact_closedBall _ _
  have hsup : supportedPair diskTwo (fun x y => G x y-F x y) := by
    intro x y hx
    have ho : 2 < ‖x‖ ∨ 2 < ‖y‖ := by
      simpa [diskTwo,Metric.mem_closedBall] using hx
    simp only [hz x y ho,H.support x y ho,sub_self]
  have hq : ‖B-A‖ ≤ h^(k+1)*schurSize := compact_schur hd
    (subtract_kernel hb H.action) (hm.sub H.measurable) hsup (by positivity) he
  have hx : h^(k+1) + 2*(h^(k+1)*schurSize) ≤ h^k := by
    calc
      _ = h^k*((1+2*schurSize)*h) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hs
  have hpow : 0 ≤ h^(k+1) := pow_nonneg hh.le _
  have hy : h^(k+1) ≤ h^(k+1)*schurSize :=
    le_mul_of_one_le_right (by positivity) schur_size
  refine ⟨hb,hm,hz,?_,?_,?_⟩
  · have hb' := norm_le_norm_sub_add B A
    have hp : h^k ≤ 1 := pow_le_one₀ hh.le hu
    linarith [H.bounded]
  · intro x y hxy
    exact (norm_le_norm_sub_add (G x y) (F x y)).trans
      ((add_le_add (he x y) (H.ordered x y hxy)).trans (by linarith))
  have hc' := ((B-A).opNorm_comp_le P).trans
    (mul_le_of_le_one_right (norm_nonneg _) hn)
  have hid : B-B.comp P = (A-A.comp P) + ((B-A)-(B-A).comp P) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply]
    abel
  rw [hid]
  exact (norm_add_le _ _).trans
    ((add_le_add H.annular ((norm_sub_le _ _).trans (add_le_add hq (hc'.trans hq)))).trans
      (by linarith))

end Helmholtz.Nontrapping.ShellGain.Late
end
