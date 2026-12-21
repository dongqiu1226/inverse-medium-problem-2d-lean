import ShortLoops
import PicardIntegral
import LargerRadius

/-!
Appendix A and Lemma 2.1. The ambient metric need not be close to
the Euclidean metric inside the disk. Quantitative escape and an
integrated comparison with the Hamilton equation control long loops.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial Helmholtz.Flow
namespace Helmholtz.Concentration.Shortening

variable {m : Plane → ℝ} {C R P T : ℝ} {X p F : ℝ → Plane}

theorem repeat_integral (g : Loop m R P X p F) (n : ℕ) :
    (∫ t in (0:ℝ)..(n:ℝ)*P, ‖F t‖) = (n:ℝ) * ∫ t in (0:ℝ)..P, ‖F t‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (∫ t in P..(n:ℝ)*P+P, ‖F t‖) = ∫ t in (0:ℝ)..(n:ℝ)*P, ‖F t‖ := by
      simpa only [zero_add, g.repeated _] using
        (intervalIntegral.integral_comp_add_right (fun t => ‖F t‖) P
          (a := (0:ℝ)) (b := (n:ℝ)*P)).symm
    rw [Nat.cast_succ, add_mul, one_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (g.cont.norm.intervalIntegrable (0:ℝ) P) (g.cont.norm.intervalIntegrable P ((n:ℝ)*P+P)),
      hs, ih]
    ring

theorem repeated_cost (g : Loop m R P X p F) {N : ℕ} (hT : T ≤ (N:ℝ)*P) :
    (∫ t in (0:ℝ)..T, ‖F t‖) ≤ (N:ℝ) * ∫ t in (0:ℝ)..P, ‖F t‖ := by
  rw [← repeat_integral g N, ← intervalIntegral.integral_add_adjacent_intervals
    (g.cont.norm.intervalIntegrable (0:ℝ) T) (g.cont.norm.intervalIntegrable T ((N:ℝ)*P))]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg_of_forall hT (fun _ => norm_nonneg _))

def EscapeAfter (m : Plane → ℝ) (R T : ℝ) : Prop :=
  ∀ Y q : ℝ → Plane, solves m Y q → energy m Y q 0 = 1 →
    ‖Y 0‖ ≤ R → R+1 < ‖Y T‖

theorem force_discrepancy (hm : Coefficient m C) (g : Loop m R P X p F)
    (he : EscapeAfter m R T) (ht : 0 < T) :
    1 ≤ 2 * (∫ t in (0:ℝ)..T, ‖F t‖) * Real.exp (rate C*T) := by
  obtain ⟨Y,q,hY,hq,hsol,hen⟩ := hamilton_exists hm (X 0) (p 0) (g.shell 0)
  have hout := he Y q hsol (hen 0) (by rw [hY]; exact g.bounded 0)
  let V := fun t => field m (C+1) (X t,p t) + ((0:Plane),F t)
  have hV : Continuous V := (hm.field_cont.comp (g.position.prodMk g.momentum)).add
    (continuous_const.prodMk g.cont)
  have hc := hm.cp
  have hd (s : ℝ) : HasDerivAt (fun t => (X t,p t)) (V s) s := by
    have hp := (momentum_bounds hm g s).2
    have hv : V s = ((2/m (X s)) • p s, force m (X s) + F s) := by
      simp only [V, field, speed, clip_small (by positivity : 0 < C+1) hp,
        Prod.mk_add_mk, add_zero]
    rw [hv]
    exact (g.dx s).prodMk (g.dp s)
  have hi := compare_integral hm.field_cont hV (unit_flow_equation hm hsol (hen 0))
    hd (rate_lower hc.le) hm.field_lip T ht.le
  have hdiff (s : ℝ) : ‖field m (C+1) (X s,p s) - V s‖ = ‖F s‖ := by
    simp [V, Prod.norm_def]
  simp only [hY,hq,sub_self,norm_zero,zero_add,hdiff] at hi
  refine le_trans ?_ hi
  rw [Prod.norm_def]
  change 1 ≤ max ‖Y T-X T‖ ‖q T-p T‖
  refine le_trans ?_ (le_max_left _ _)
  linarith [g.bounded T, norm_sub_norm_le (Y T) (X T)]

theorem force_gap {D : Set (Plane → ℝ)} (hc : compactC1 D)
    (hm : ∀ m ∈ D, Coefficient m C) (hf : ∀ m ∈ D, flatOutside m R)
    (he : ∀ m ∈ D, leaves m R) (hC : 0 < C) :
    ∃ d : ℝ, 0 < d ∧ ∀ m ∈ D, ∀ (P : ℝ) (X p F : ℝ → Plane),
      Loop m R P X p F → d ≤ ∫ t in (0:ℝ)..P, ‖F t‖ := by
  have hRR : R ≤ R+1 := by linarith
  have hf' (m) (h : m ∈ D) : flatOutside m (R+1) :=
    fun z hz => hf m h z (hRR.trans_lt hz)
  have he' (m) (h : m ∈ D) : leaves m (R+1) :=
    (he m h).enlarge (hm m h) (hf m h) hRR
  obtain ⟨T,hT,hout⟩ := uniform_no_return hc hm hf' he'
  have h₀ := shortTime_pos hC
  obtain ⟨N,hN⟩ := exists_nat_gt (T / shortTime C)
  have hn := (div_pos hT h₀).trans hN
  let c := 2*(N:ℝ)*Real.exp (rate C*T)
  have hp : 0 < c := by unfold c; positivity
  refine ⟨min (1/C/2) (1/c),lt_min (by positivity) (by positivity),?_⟩
  intro m h P X p F g
  rcases le_total P (shortTime C) with hP | hP
  · exact (min_le_left _ _).trans (short_force (hm m h) g hP)
  have ht : T ≤ (N:ℝ)*P := ((div_lt_iff₀ h₀).mp hN).le.trans
    (mul_le_mul_of_nonneg_left hP hn.le)
  have he₀ : EscapeAfter m R T := by
    intro Y p' hsol hE hy
    exact hout m h Y p' hsol 0 T hE (hy.trans hRR) (by rw [sub_zero,abs_of_pos hT])
  have h₁ := force_discrepancy (hm m h) g he₀ hT
  have h₂ := repeated_cost g ht
  refine (min_le_right _ _).trans ((div_le_iff₀ hp).mpr ?_)
  calc
    _ ≤ _ := h₁
    _ ≤ 2 * ((N:ℝ) * ∫ t in (0:ℝ)..P, ‖F t‖) * Real.exp (rate C*T) := by
      gcongr
    _ = _ := by unfold c; ring

/-- A one-dimensional Cauchy inequality in the periodic parameter.
This proof is valid independently of signs of a curvature. -/
theorem period_cauchy {g : ℝ → ℝ} (hg : Continuous g) (hp : 0 < P) :
    (∫ t in (0:ℝ)..P, g t)^2 ≤ P * ∫ t in (0:ℝ)..P, g t^2 := by
  let mass := ∫ t in (0:ℝ)..P, g t
  have h₀ := hg.intervalIntegrable (μ := volume) 0 P
  have h₂ : IntervalIntegrable (fun t => g t ^ 2) volume 0 P := (hg.pow 2).intervalIntegrable (μ := volume) 0 P
  have hi : (∫ t in (0:ℝ)..P, 2*P*mass*g t) ≤
      ∫ t in (0:ℝ)..P, P^2*g t^2 + mass^2 := by
    refine intervalIntegral.integral_mono_on hp.le (h₀.const_mul _)
      ((h₂.const_mul _).add intervalIntegrable_const) ?_
    intro t _
    nlinarith only [sq_nonneg (P*g t-mass)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h₂.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hi
  apply le_of_mul_le_mul_left _ hp
  unfold mass at hi
  linarith only [hi]

#print axioms repeat_integral
#print axioms repeated_cost
#print axioms force_discrepancy
#print axioms force_gap
#print axioms period_cauchy

end Helmholtz.Concentration.Shortening
end
