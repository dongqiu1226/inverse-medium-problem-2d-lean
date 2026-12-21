import Helmholtz.P1Truncate

/-!
Class C. Lemma 5.9, source/main.tex 3151–3157 and 3221–3231.
The cutoff is common. Only the exterior phase identities and the
vertical gain for individual metric coefficients are used.
-/
noncomputable section
namespace Helmholtz.P1Stretch
open Helmholtz.Data Metric Set
open Helmholtz.Concentration (AreaWitness MetricJet)
set_option maxHeartbeats 1000000

def ExteriorJets (c C h : ℝ) (J : ℕ) (μ ν : MetricJet) :=
  ∀ z : Plane, ‖z‖ < 1/2 → ∀ j < J-1,
    (c < |z 0| → μ (j+2) z = ν (j+2) z) ∧
    (1/8 ≤ |z 1| →
      |μ (j+2) z| ≤ C*h^((J:ℝ)+2) ∧ |ν (j+2) z| ≤ C*h^((J:ℝ)+2))

theorem exterior_jet {c C h : ℝ} {J : ℕ} {μ ν : MetricJet}
    (hc : c < 1/32) (hC : 0 ≤ C) (hh : 0 < h) (he : ExteriorJets c C h J μ ν)
    {z : Plane} (hz : 1/6 ≤ ‖z‖) :
    |localCut z * ((∑ j ∈ Finset.range (J-1), μ (j+2) z) -
      (∑ j ∈ Finset.range (J-1), ν (j+2) z))| ≤ 2*J*C*h^((J:ℝ)+2) := by
  by_cases hu : ‖z‖ < 1/2
  · rw [abs_mul,abs_of_nonneg (localCut.nonneg (x := z)),← Finset.sum_sub_distrib]
    refine (mul_le_of_le_one_left (abs_nonneg _) (localCut.le_one (x := z))).trans
      ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    calc
      _ ≤ ∑ _j ∈ Finset.range (J-1), 2*C*h^((J:ℝ)+2) := by
        refine Finset.sum_le_sum ?_
        intro j hj
        obtain ⟨h₁,h₂⟩ := he z hu j (Finset.mem_range.mp hj)
        rcases lt_or_ge c |z 0| with h|h
        · rw [h₁ h,sub_self,abs_zero]
          positivity
        have hnorm : ‖z‖^2 = |z 0|^2 + |z 1|^2 := by
          rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs]
        have hy : 1/8 ≤ |z 1| := by
          have hx := pow_le_pow_left₀ (abs_nonneg _) (h.trans hc.le) 2
          nlinarith [abs_nonneg (z 1)]
        obtain ⟨hv,hw⟩ := h₂ hy
        exact (abs_sub _ _).trans (by linarith only [hv,hw])
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        have ht : ((J-1:ℕ):ℝ) ≤ J := by exact_mod_cast Nat.sub_le J 1
        refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
        exact le_of_eq (by ring)
  have hz' : localCut z = 0 := localCut.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.mp hu)
  rw [hz',zero_mul,abs_zero]
  positivity

theorem sqrt_gap {x y : ℝ} (hx : 1/4 ≤ x) (hy : 1/4 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x-y| := by
  have h₁ : 1/2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have h₂ : 1/2 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by linarith)
  have h₃ : 1 ≤ |Real.sqrt x + Real.sqrt y| := by
    exact (by linarith : 1 ≤ Real.sqrt x + Real.sqrt y).trans (le_abs_self _)
  refine (le_mul_of_one_le_right (abs_nonneg _) h₃).trans ?_
  rw [← abs_mul,show (Real.sqrt x - Real.sqrt y)*(Real.sqrt x + Real.sqrt y) =
    Real.sqrt x ^ 2 - Real.sqrt y ^ 2 by ring,
    Real.sq_sqrt (by linarith : 0 ≤ x),Real.sq_sqrt (by linarith : 0 ≤ y)]

theorem exterior_sqrt {q : Plane → ℝ} {G : Plane → ℂ} {c m k C : ℝ} {r D J : ℕ}
    (hc : c < 1/32) (hw : AreaWitness c r D q G) (hm : 5 ≤ m) (hC : 0 ≤ C) :
    ∃ t : ℝ, 0 < t ∧ ∀ h ∈ Ioo 0 t, ∀ (u v : Medium) (μ ν : MetricJet),
      u.n = corrected q m k h (J-1) μ → v.n = corrected q m (-k) h (J-1) ν →
      tailBound m C h (J-1) μ → tailBound m C h (J-1) ν →
      ExteriorJets c C h J μ ν → ∀ z : Plane, 1/6 ≤ ‖z‖ →
      |Real.sqrt (u.n z) - Real.sqrt (v.n z)| ≤ 2*J*C*h^((J:ℝ)+2) := by
  obtain ⟨ρ,hρ,hb⟩ := compressed_support hc hw.2.2.1 hw.2.2.2.1
  let B := ((J-1:ℕ):ℝ)*C
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨min ρ (min 1 ((1/2)/(B+1))),by positivity,?_⟩
  intro h hh u v μ ν hu hv hμ hν he z hz
  obtain ⟨hr,h₁,ht⟩ := (show h < ρ ∧ h < 1 ∧ h < (1/2)/(B+1) by
    simpa only [lt_min_iff] using hh.2)
  have hp := hh.1
  have hq : q (stretch h z) = 0 := by
    by_contra hn
    exact not_lt.mpr hz (hb h hp hr z hn)
  have hl : B * h^(2*m-4) ≤ 1/2 := by
    have h₁' := Real.rpow_le_rpow_of_exponent_ge hp h₁.le (by linarith : 1 ≤ 2*m-4)
    rw [Real.rpow_one] at h₁'
    have ht' := (lt_div_iff₀ (by positivity : 0 < B+1)).mp ht
    exact (mul_le_mul_of_nonneg_left h₁' hB).trans (by linarith)
  have hb' (α : MetricJet) (ha : tailBound m C h (J-1) α) :
      1/4 ≤ 1 + localCut z * ∑ j ∈ Finset.range (J-1), α (j+2) z := by
    have h := (tail_bound hm hC hp h₁.le ha z).trans hl
    linarith [(abs_le.mp h).1]
  rw [hu,hv,corrected,corrected,hq,mul_zero,mul_zero,zero_add,zero_add]
  refine (sqrt_gap (hb' μ hμ) (hb' ν hν)).trans ?_
  rw [add_sub_add_left_eq_sub,← mul_sub]
  exact exterior_jet hc hC hp he hz

#print axioms exterior_jet
#print axioms sqrt_gap
#print axioms exterior_sqrt
end Helmholtz.P1Stretch
end
