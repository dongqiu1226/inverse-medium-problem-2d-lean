import GeMetricRegular

/-!
Appendix B.2, lines 2958 and 2982. Classification C.
The family is C²-close on the full open parameter window. The same
threshold in h works for every coefficient family obeying the mixed
bounds and for every distinct pair of endpoints in the closed disk.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {J : ℕ} {μ : MetricJet} {h m C δ : ℝ}

theorem window_zero : (0:ℝ) ∈ Window := by
  exact ⟨by norm_num,zero_lt_one⟩

theorem window_abs {u : ℝ} (hu : u ∈ Window) : |u| ≤ 1 :=
  abs_le.mpr ⟨hu.1.le,hu.2.le⟩

theorem near_flat (hb : scaledBound J μ C h m) (hm : 5 ≤ m)
    (hC : 0 < C) (hh : h ∈ Ioo 0 1) :
    NearFlat (C*h) (scaledMetric μ J h) := by
  intro s hs z hz k hk
  have h₁ := hb 0 (Nat.zero_le _) k (by omega) z hz s (window_abs hs)
  have h₂ : (1:ℝ) ≤ m-1-(k:ℝ) := by
    have hk' : (k:ℝ) ≤ 2 := by exact_mod_cast hk
    linarith
  have h₃ := Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le h₂
  rw [Real.rpow_one] at h₃
  simp only [iteratedDeriv_zero] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left h₃ hC.le)

theorem NearFlat.restrict {M : MetricFamily} {δ' : ℝ} (hf : NearFlat δ M)
    (hδ : δ ≤ δ') : NearFlat δ' M :=
  fun u hu z hz k hk ↦ (hf u hu z hz k hk).trans hδ

theorem NearFlat.control {M : MetricFamily} (hf : NearFlat δ M)
    {u : ℝ} (hu : u ∈ Window) {z : Plane} (hz : z ∈ U) : |M z u - 1| ≤ δ := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hf u hu z hz 0 (by norm_num)

theorem NearFlat.pinched {M : MetricFamily} (hf : NearFlat δ M) (hδ : δ ≤ 1/2)
    {u : ℝ} (hu : u ∈ Window) {z : Plane} (hz : z ∈ U) :
    1/2 ≤ M z u ∧ M z u ≤ 3/2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((hf.control hu hz).trans hδ)
  constructor <;> linarith

theorem uniform_endpoints (bSimple : SimpleEndpoint) (hC : 0 < C) (hm : 5 ≤ m)
    (J : ℕ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h ∈ Ioo 0 h₀, ∀ μ : MetricJet,
      MetricSmooth J μ → scaledBound J μ C h m →
      NearFlat (1/2) (scaledMetric μ J h) ∧
      ∀ z ∈ K, ∀ z' ∈ K, z ≠ z' →
        ∃ (x p : Trajectory) (g : Multiplier),
          RayFamily (J+2) (scaledMetric μ J h) z z' x p g := by
  obtain ⟨δ,hδ,H⟩ := bSimple
  let b := min δ (1/2)
  have hb : 0 < b := lt_min hδ (by norm_num)
  refine ⟨min 1 (b/C),lt_min zero_lt_one (div_pos hb hC),min_le_left _ _,?_⟩
  intro h hh μ hc hd
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hh.2
  have hp : C*h ≤ b := by rw [mul_comm]; exact ((lt_div_iff₀ hC).mp hr).le
  have hf := (near_flat hd hm hC ⟨hh.1,hl⟩).restrict hp
  have h₁ := hf.restrict (min_le_right δ (1/2))
  refine ⟨h₁,H (J+2) (by omega) _ (scaled_window hc h)
    (hf.restrict (min_le_left δ (1/2))) ?_⟩
  intro z hz u hu
  exact lt_of_lt_of_le (by norm_num) (h₁.pinched le_rfl hu hz).1

#print axioms window_zero
#print axioms window_abs
#print axioms near_flat
#print axioms NearFlat.restrict
#print axioms NearFlat.control
#print axioms NearFlat.pinched
#print axioms uniform_endpoints
end Helmholtz.Concentration.BTwo.Ge
end
