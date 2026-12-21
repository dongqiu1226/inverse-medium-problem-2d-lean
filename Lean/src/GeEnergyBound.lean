import GeVariationAbsorb

/-!
Appendix B.2, line 3000. Classification C.
All orders of the squared distance follow by evaluating the conserved
energy once, at the initial endpoint. This avoids differentiating a
time integral or choosing a time depending on the parameter.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def energyCost (N : ℕ) (C : ℝ) :=
  productCost N (1 + rowCost N 2 C N) (speedCost N 2)

variable {N J : ℕ} {μ : MetricJet} {x p : Trajectory} {g : Multiplier}
  {z z' : Plane} {C h s : ℝ} {M : MetricFamily}

theorem RayFamily.smooth (hr : RayFamily (J+2) M z z' x p g)
    (hc : WindowC (J+3) M) (hz : z ∈ K) (hs : s ∈ Window) :
    NearC (J+1) (travel M z z') s := by
  have ht : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
  have hg := (hr.2.2.1.parameter ht hs).mono (show J+1 ≤ J+2 by omega)
  have h₁ := (hc z (K_sub_U hz) s hs).mono (show J+1 ≤ J+3 by omega)
  have h₂ : ContDiff ℝ (J+1 : ℕ) (fun u : ℝ ↦ (z,u)) :=
    contDiff_const.prodMk contDiff_id
  have hm : NearC (J+1) (M z) s := h₁.comp (NearC.of_contDiff h₂ _)
  have h₃ : NearC (J+1) (fun u ↦ g 0 u * M z u) s := by
    filter_upwards [hg,hm] with u hu hv
    exact hu.mul hv
  apply h₃.congr
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  have h := (hr.2.2.2.2.1 0 ht u hu).2.2
  rw [(hr.2.2.2.1 u hu).1] at h
  exact h.symm

theorem speed_cap {v : ℝ → Plane} (hv : componentCap N 1 s 2 v) (hn : 0 < N) :
    Cap N 1 s N (speedCost N 2) (fun u ↦ speedSq (v u)) :=
  ((hv 0).mul (hv 0) le_rfl hn le_rfl).add ((hv 1).mul (hv 1) le_rfl hn le_rfl)

theorem energy_bound (hr : RayFamily (J+2) (scaledMetric μ J h) z z' x p g)
    (hm : MetricSmooth J μ) (hb : smallRows J (scaledMetric μ J h) C h)
    (hf : NearFlat (1/2) (scaledMetric μ J h))
    (hz : z ∈ K) (hz' : z' ∈ K) (hne : z ≠ z') (hs : s ∈ Window)
    (hC : 0 ≤ C) (hh : h ∈ Ioo 0 1)
    (hK : ∀ j ≤ J+1, variationCost j 2 C * h < 1) :
    let d := travel (scaledMetric μ J h) z z'
    Cap (J+1) 1 s (J+1) (energyCost (J+1) C) (fun u ↦ d u * d u) := by
  have ht : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
  have H := all_orders hr hm hb hf hz hz' hne hs hC hh hK
  have he : earlier x (velocityRay p g) s h (J+1) := fun i hi hi' ↦ H i hi hi'.le
  have hn : 0 < J+1 := Nat.succ_pos J
  have hN : held x (velocityRay p g) s (J+1) (h*1) := by
    rw [mul_one]
    exact H _ hn le_rfl
  obtain ⟨hx,hv⟩ := motion_variations hr.1 (hr.2.1.velocity hr.2.2.1)
    le_rfl hh le_rfl hs ht (bounded_speed hr hm hf hz hz' hne ht hs) he hN
  have hu := K_sub_U (hr.2.2.2.2.1 _ ht _ hs).1
  have ha := metric_cap (scaled_window hm h) hb hx hu hs hC hh le_rfl le_rfl
  apply (ha.mul (speed_cap hv hn) le_rfl hn le_rfl).congr
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  simpa only [pow_two] using (energy_identity hr ht hu).symm

#print axioms RayFamily.smooth
#print axioms speed_cap
#print axioms energy_bound
end Helmholtz.Concentration.BTwo.Ge
end
