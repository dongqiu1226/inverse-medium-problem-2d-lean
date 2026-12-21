import Helmholtz.Data

/-! Uniform Fourier estimates on compact parameter slabs. For a smooth family
with a fixed compact support, derive uniform L¹ bounds of spatial derivatives
from the joint derivatives, and then polynomial decay by integration by parts. -/
noncomputable section
open Filter MeasureTheory Set Helmholtz.Data
open scoped Topology ContDiff FourierTransform Real
namespace Helmholtz.Instability.Strip

variable {g : ℝ → Plane → ℂ}

theorem jet_joint (hg : ContDiff ℝ ∞ (Function.uncurry g)) (m : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => iteratedFDeriv ℝ m (g p.1) p.2) := by
  induction m with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Plane ℂ).symm.contDiff.comp hg
  | succ m ih =>
    let h (p : ℝ × Plane) (x : Plane) := iteratedFDeriv ℝ m (g p.1) x
    have hh : ContDiff ℝ ∞ (Function.uncurry h) :=
      ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have hd : ContDiff ℝ ∞ (fun p : ℝ × Plane => fderiv ℝ (h p) p.2) :=
      hh.fderiv contDiff_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => Plane) ℂ).symm.contDiff.comp hd

theorem jet_L1 (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hs : ∀ v, tsupport (g v) ⊆ Metric.closedBall 0 3) (m : ℕ) :
    ∃ C : ℝ, ∀ v ∈ Icc (0:ℝ) 1, (∫ z : Plane, ‖iteratedFDeriv ℝ m (g v) z‖) ≤ C := by
  let s := Metric.closedBall (0:Plane) 3
  have hc : IsCompact s := isCompact_closedBall _ _
  obtain ⟨B,hB⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).prod hc).exists_bound_of_continuousOn
    (jet_joint hg m).continuous.continuousOn
  refine ⟨volume.real s * B,fun v hv => ?_⟩
  have hgv : HasCompactSupport (g v) := hc.of_isClosed_subset (isClosed_tsupport _) (hs v)
  have hi : Integrable (iteratedFDeriv ℝ m (g v)) volume := ((jet_joint hg m).continuous.comp
    (continuous_const.prodMk continuous_id : Continuous (fun z : Plane => (v,z)))).integrable_of_hasCompactSupport
      (hgv.iteratedFDeriv m)
  have hb : Integrable (s.indicator (fun _ => B)) volume :=
    (integrableOn_const (hc.measure_lt_top (μ:=volume)).ne).integrable_indicator hc.measurableSet
  refine (integral_mono hi.norm hb ?_).trans_eq ?_
  · intro z
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz]
      exact hB (v,z) ⟨hv,hz⟩
    rw [indicator_of_notMem hz]
    have he : iteratedFDeriv ℝ m (g v) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (hs v (tsupport_iteratedFDeriv_subset m h)))
    simp [he]
  · rw [integral_indicator_const B hc.measurableSet,smul_eq_mul]

theorem jet_decay (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hs : ∀ v, tsupport (g v) ⊆ Metric.closedBall 0 3) (m : ℕ) :
    ∃ C : ℝ, ∀ v ∈ Icc (0:ℝ) 1, ∀ ξ : Plane, ‖ξ‖^m * ‖𝓕 (g v) ξ‖ ≤ C := by
  choose C hC using jet_L1 hg hs
  let S := Finset.range (0+1) ×ˢ Finset.range (m+1)
  refine ⟨(2:ℝ)^m * ∑ p ∈ S, C p.2,fun v hv ξ => ?_⟩
  have hc : ContDiff ℝ ∞ (g v) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hk : HasCompactSupport (g v) := (isCompact_closedBall (0:Plane) 3).of_isClosed_subset
    (isClosed_tsupport _) (hs v)
  have hu := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K:=0) (N:=⊤) (k:=0) (n:=m) hc
    (fun k n _ _ => ((continuous_norm.pow k).mul
      ((contDiff_infty.mp hc n).continuous_iteratedFDeriv le_rfl).norm).integrable_of_hasCompactSupport
        ((hk.iteratedFDeriv n).norm.mul_left)) (by simp) (by simp) ξ
  simp only [norm_iteratedFDeriv_zero,pow_zero,one_mul,Nat.cast_zero,mul_zero,zero_add] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity))
  intro p hp
  have hp₀ : p.1 = 0 := by
    have := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    omega
  simp only [hp₀,pow_zero,one_mul]
  exact hC p.2 v hv

theorem uniform_decay (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hs : ∀ v, tsupport (g v) ⊆ Metric.closedBall 0 3) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Icc (0:ℝ) 1, ∀ ξ : Plane,
      (1 + ‖ξ‖)^m * ‖𝓕 (g v) ξ‖ ≤ C := by
  obtain ⟨A,hA⟩ := jet_decay hg hs 0
  obtain ⟨B,hB⟩ := jet_decay hg hs m
  refine ⟨2^m * (max 1 (max A B)), by positivity, fun v hv ξ => ?_⟩
  rcases le_total ‖ξ‖ 1 with h|h
  · have hn : ‖𝓕 (g v) ξ‖ ≤ A := by simpa using hA v hv ξ
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (hn.trans ((le_max_left _ _).trans (le_max_right _ _))) (norm_nonneg _) (by positivity)
  · refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (show 1 + ‖ξ‖ ≤ 2*‖ξ‖ by linarith) m) (norm_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hB v hv ξ).trans
      ((le_max_right _ _).trans (le_max_right _ _))) (by positivity)

#print axioms jet_joint
#print axioms jet_L1
#print axioms jet_decay
#print axioms uniform_decay
end Helmholtz.Instability.Strip
end
