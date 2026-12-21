import GeAccelerationCost

/-!
Appendix B.2, lines 2990–2999. Classification C.
The mixed prior gives a factor h² in the gradient even after all the
parameter derivatives. One factor h will pay for the scaling of the
variation. The other provides strict absorption for small h.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {N J : ℕ} {A B C h s t : ℝ} {M : MetricFamily}
  {y : ℝ → Plane} {x p : Trajectory} {g : Multiplier}

theorem metric_cap (hc : WindowC (J+3) M) (hb : smallRows J M C h)
    (hy : MovingAt N A s B h y) (hz : y s ∈ U) (hs : s ∈ Window)
    (hC : 0 ≤ C) (hh : h ∈ Ioo 0 1) (ha : 1 ≤ A) (hn : N ≤ J+1) :
    Cap N A s N (1 + rowCost N B C N) (fun u ↦ M (y u) u) := by
  have h₀ := controlled_rows hc hb hy hz hs hC hh.1 ha le_rfl
    (i := 0) (w := []) (by omega) (by simp; omega)
  have h₁ := (Cap.fixed ha s 1 N).add (h₀.smul (h^2))
  have he : (fun u ↦ M (y u) u) =ᶠ[𝓝 s]
      (fun u ↦ 1 + h^2 * clocked M h y 0 [] u) :=
    Filter.Eventually.of_forall (fun u ↦ (normalized_empty M hh.1 _ _).symm)
  apply (h₁.congr he).resize ha le_rfl
  rw [abs_one,abs_of_nonneg (sq_nonneg _)]
  have hR := hC.trans (rowCost_lower N hy.2.1 hC N)
  have ht := hh.1
  have hu := hh.2.le
  have h₂ : h^2 ≤ 1 := by nlinarith
  have h₃ := mul_le_of_le_one_left (mul_nonneg hR ht.le) h₂
  exact add_le_add le_rfl (h₃.trans (mul_le_of_le_one_right hR hu))

theorem gradient_cap (hc : WindowC (J+3) M) (hb : smallRows J M C h)
    (hy : MovingAt N A s B h y) (hz : y s ∈ U) (hs : s ∈ Window)
    (hC : 0 ≤ C) (hh : h ∈ Ioo 0 1) (ha : 1 ≤ A) (hn : N ≤ J+1) :
    fieldCap N A s (rowCost N B C N * h^2) (fun u ↦ metricGrad M (y u) u) := by
  intro l
  have h₀ := controlled_rows hc hb hy hz hs hC hh.1 ha le_rfl
    (i := 0) (w := [l]) (by omega) (by simp; omega)
  have h₁ := h₀.smul h
  rw [abs_of_pos hh.1,show h * (rowCost N B C N * h) = rowCost N B C N * h^2 by ring] at h₁
  apply h₁.congr
  filter_upwards [hy.1.at_point.continuousAt.eventually (isOpen_ball.eventually_mem hz),
    isOpen_Ioo.mem_nhds hs] with u hu hv
  exact (normalized_single hc hu hv hh.1 l).symm

def variationCost (N : ℕ) (B C : ℝ) :=
  accelerationCost N B (rowCost N B C N) (1 + rowCost N B C N)

theorem variation_bound (hc : WindowC (J+3) M) (hb : smallRows J M C h)
    (hf : NearFlat (1/2) M) (hy : MovingAt N A s B h (x t))
    (hv : componentCap N A s B (velocityRay p g t)) (hz : x t s ∈ U) (hs : s ∈ Window)
    (hC : 0 ≤ C) (hh : h ∈ Ioo 0 1) (ha : 1 ≤ A) (hn : N ≤ J+1)
    (hn₀ : 0 < N) (l : Fin 2) :
    |rc (fun u ↦ acceleration M x p g t u l) s N| ≤ variationCost N B C * h^2 * A := by
  have hu := gradient_cap hc hb hy hz hs hC hh ha hn
  have hm := metric_cap hc hb hy hz hs hC hh ha hn
  have ht := acceleration_cap hv hu hm (hf.pinched le_rfl hs hz).1 ha hn₀ l
  have h := ht.2.2 N le_rfl
  rw [weight,if_neg (lt_irrefl N)] at h
  exact h

#print axioms metric_cap
#print axioms gradient_cap
#print axioms variation_bound
end Helmholtz.Concentration.BTwo.Ge
end
