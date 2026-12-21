import Helmholtz.P1Stretch
import Helmholtz.Concentration

/-!
Class C. Lemma 5.9, source/main.tex 3086–3129.
Keep the explicit cutoff and all higher orders. No norm gap for the
constructed media is assumed. The coefficient estimates and first-order
identity are the remaining inputs from the eikonal construction.
-/
noncomputable section
namespace Helmholtz.P1Stretch
open Helmholtz.Data Metric Set
open Helmholtz.Concentration (AreaWitness MetricJet)
set_option maxHeartbeats 1000000

theorem compressed_support {q : Plane → ℝ} {c : ℝ}
    (hc : c < 1/32) (hq : HasCompactSupport q)
    (hs : tsupport q ⊆ {z : Plane | |z 0| ≤ c}) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ z : Plane, q (stretch h z) ≠ 0 → ‖z‖ < 1/6 := by
  obtain ⟨R,hR,hb⟩ := hq.isBounded.exists_pos_norm_lt
  refine ⟨(1/8)/R,by positivity,?_⟩
  intro h hh ht z hz
  have hmem : stretch h z ∈ tsupport q := subset_closure hz
  have hx := hs hmem
  change |z 0| ≤ c at hx
  have he (w : Plane) : ‖w‖^2 = |w 0|^2 + |w 1|^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs]
  have hy : |z 1/h| < R := by
    have hl := pow_lt_pow_left₀ (hb _ hmem) (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [he] at hl
    change |z 0|^2 + |z 1/h|^2 < R^2 at hl
    nlinarith [sq_nonneg |z 0|,abs_nonneg (z 1/h)]
  rw [abs_div,abs_of_pos hh,div_lt_iff₀ hh] at hy
  have hb' : |z 1| < 1/8 := hy.trans (by rw [mul_comm]; exact (lt_div_iff₀ hR).mp ht)
  have hx' : |z 0| ≤ 1/32 := hx.trans hc.le
  have hx'' := pow_le_pow_left₀ (abs_nonneg _) hx' 2
  have hy'' := pow_le_pow_left₀ (abs_nonneg _) hb'.le 2
  nlinarith only [he z,hx'',hy'',norm_nonneg z]

def localCut : ContDiffBump (0:Plane) := ⟨1/3,1/2,by norm_num,by norm_num⟩

/-- J coefficients starting at degree 2. -/
def corrected (q : Plane → ℝ) (m k h : ℝ) (J : ℕ) (μ : MetricJet) (z : Plane) :=
  1 + localCut z * (2*k*h^m*q (stretch h z) +
    ∑ j ∈ Finset.range J, μ (j+2) z)

def tailBound (m C h : ℝ) (J : ℕ) (μ : MetricJet) : Prop :=
  ∀ z : Plane, ‖z‖ < 1/2 → ∀ j < J,
    |μ (j+2) z| ≤ C * h ^ ((((j:ℝ)+2)*(m-5/2))+1)

theorem tail_bound {m C h : ℝ} {J : ℕ} {μ : MetricJet}
    (hm : 5 ≤ m) (hC : 0 ≤ C) (hh : 0 < h) (h₁ : h ≤ 1)
    (ht : tailBound m C h J μ) (z : Plane) :
    |localCut z * ∑ j ∈ Finset.range J, μ (j+2) z| ≤ J*C*h^(2*m-4) := by
  by_cases hz : ‖z‖ < 1/2
  · rw [abs_mul,abs_of_nonneg (localCut.nonneg (x := z))]
    refine (mul_le_of_le_one_left (abs_nonneg _) (localCut.le_one (x := z))).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range J, C*h^(2*m-4) := by
        refine Finset.sum_le_sum (fun j hj => (ht z hz j (Finset.mem_range.mp hj)).trans ?_)
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.rpow_le_rpow_of_exponent_ge hh h₁
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (show 0 ≤ m-5/2 by linarith)]
      _ = _ := by simp [mul_assoc]
  · have he : localCut z = 0 := localCut.zero_of_le_dist (by
      rw [dist_zero_right]; exact le_of_not_gt hz)
    rw [he,zero_mul,abs_zero]
    positivity

theorem corrected_sizes {q : Plane → ℝ} {G : Plane → ℂ} {c m k C : ℝ} {r D : ℕ}
    (hc : c < 1/32) (hw : AreaWitness c r D q G) (hm : 5 ≤ m) (hk : 0 < k) (hC : 0 ≤ C)
    (J : ℕ) :
    ∃ A h₀ : ℝ, 0 < A ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ (u v : Medium) (μ ν : MetricJet),
      u.n = corrected q m k h J μ → v.n = corrected q m (-k) h J ν →
      tailBound m C h J μ → tailBound m C h J ν →
      A*h^m ≤ uniformError u v ∧ A*h^(m+1/2) ≤ energyError u v := by
  obtain ⟨hne,hq,hcp,hs,_⟩ := hw
  obtain ⟨ρ,hρ,hsmall⟩ := compressed_support hc hcp hs
  obtain ⟨A,t,hA,ht,hsize⟩ := stretched_sizes hq.continuous hne hk hm
    (show 0 ≤ 2*J*C by positivity)
  refine ⟨A,min ρ (min t 1),hA,by positivity,?_⟩
  intro h hh hh' u v μ ν hu hv hμ hν
  obtain ⟨hr,ht',h₁⟩ := (show h < ρ ∧ h < t ∧ h < 1 by simpa only [lt_min_iff] using hh')
  apply hsize h hh ht' u v
  intro z
  have hp : localCut z * q (stretch h z) = q (stretch h z) := by
    by_cases hn : q (stretch h z) = 0
    · simp [hn]
    rw [localCut.one_of_mem_closedBall (by
      rw [mem_closedBall,dist_zero_right]; exact (hsmall h hh hr z hn).le.trans (by norm_num [localCut])),one_mul]
  rw [hu,hv,corrected,corrected]
  have he : 1 + localCut z * (2*k*h^m*q (stretch h z) + ∑ j ∈ Finset.range J, μ (j+2) z)
      - (1 + localCut z * (2*(-k)*h^m*q (stretch h z) + ∑ j ∈ Finset.range J, ν (j+2) z))
      - 4*k*h^m*q (stretch h z) =
      localCut z * (∑ j ∈ Finset.range J, μ (j+2) z)
        - localCut z * (∑ j ∈ Finset.range J, ν (j+2) z) := by
    linear_combination 4*k*h^m*hp
  rw [he]
  refine (abs_sub _ _).trans ?_
  linarith only [tail_bound hm hC hh h₁.le hμ z,tail_bound hm hC hh h₁.le hν z]

#print axioms compressed_support
#print axioms tail_bound
#print axioms corrected_sizes
end Helmholtz.P1Stretch
end
