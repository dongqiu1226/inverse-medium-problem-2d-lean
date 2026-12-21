import Helmholtz.SmoothTrace

/- Appendix B.1, lines 2889–2903. Class C.
Decay on both components of the complement of the pole interval.
No differentiability of a boundary limit is postulated. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace Helmholtz.Concentration.Lines
open Metric

def moment (n l : ℕ) (T : ℝ) :=
  ∫ t in (-1:ℝ)..1, Poles.weight T n t * jet l t

theorem no_pole {T : ℝ} (h : 1 < |T|) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    T-t ≠ 0 := by
  intro he
  rw [sub_eq_zero.mp he] at h
  exact (not_le.mpr h) (abs_le.mpr ht)

theorem weight_derivative_both {T t : ℝ} (ht : T-t ≠ 0) (n : ℕ) :
    HasDerivAt (Poles.weight T n) (((n:ℝ)+1) * Poles.weight T (n+1) t) t := by
  have hv : HasDerivAt (fun y : ℝ => T-y) (-1) t := (hasDerivAt_id' t).const_sub T
  have hi : HasDerivAt (fun y : ℝ => (T-y)⁻¹) (((T-t)⁻¹)^2) t := by
    simpa only [Pi.inv_def,neg_neg,one_div,inv_pow] using hv.inv ht
  have hp := hi.pow (n+1)
  have he : ((n+1 : ℕ) : ℝ) * ((T-t)⁻¹)^(n+1-1) * ((T-t)⁻¹)^2 =
      ((n:ℝ)+1) * Poles.weight T (n+1) t := by
    rw [Nat.add_sub_cancel,mul_assoc,← pow_add]
    simp only [Poles.weight,Nat.cast_add,Nat.cast_one,show n+2 = n+1+1 by omega]
  rw [he] at hp
  exact hp

theorem transfer_derivative (n l : ℕ) {T : ℝ} (h : 1 < |T|) :
    moment n (l+1) T = -(((n:ℝ)+1) * moment (n+1) l T) := by
  have hu : [[(-1:ℝ),1]] = Icc (-1:ℝ) 1 := uIcc_of_le (by norm_num)
  have hc : ContinuousOn (fun t => ((n:ℝ)+1) * Poles.weight T (n+1) t) [[(-1:ℝ),1]] := by
    rw [hu]
    apply continuousOn_const.mul
    intro t ht
    exact (weight_derivative_both (no_pole h ht) (n+1)).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (-1:ℝ)) (b := 1) (u := Poles.weight T n)
    (u' := fun t => ((n:ℝ)+1) * Poles.weight T (n+1) t)
    (v := jet l) (v' := jet (l+1))
    (fun t ht => weight_derivative_both (no_pole h (by rwa [hu] at ht)) n)
    (fun t _ => jet_derivative l t) hc.intervalIntegrable
    ((jet_continuous (l+1)).intervalIntegrable _ _)
  have hp : jet l 1 = 0 := Poles.jets_zero bump_support l (by simp)
  have hm : jet l (-1) = 0 := Poles.jets_zero bump_support l (by simp)
  unfold moment
  rw [he,hp,hm,mul_zero,mul_zero,sub_zero,zero_sub]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

theorem moment_decay (n l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ |T| →
      |moment n l T| * (|T|/2)^(n+l+1) ≤ C := by
  induction l generalizing n with
  | zero =>
    obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).exists_bound_of_continuousOn
      (jet_continuous 0).continuousOn
    let B := |M|+1
    have hb : 0 < B := by unfold B; positivity
    refine ⟨B*2,by positivity,?_⟩
    intro T hT
    let s := |T|/2
    have hs : 0 < s := by unfold s; linarith
    have hi : ‖moment n 0 T‖ ≤ (B/s^(n+1)) * |(1:ℝ)- -1| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le (by norm_num)] at ht
      have ht' : t ∈ Icc (-1:ℝ) 1 := ⟨ht.1.le,ht.2⟩
      have h₁ : s ≤ |T-t| := by
        unfold s
        linarith [abs_le.mpr ht',abs_sub_abs_le_abs_sub T t]
      have h₂ : ‖jet 0 t‖ ≤ B := (hM t ht').trans (by unfold B; linarith [le_abs_self M])
      rw [norm_mul,Poles.weight,norm_pow,norm_inv,Real.norm_eq_abs, inv_pow,
        mul_comm,← div_eq_mul_inv]
      exact div_le_div₀ hb.le h₂ (by positivity) (pow_le_pow_left₀ hs.le h₁ _)
    rw [Real.norm_eq_abs,show |(1:ℝ)- -1| = 2 by norm_num, div_mul_eq_mul_div] at hi
    exact (le_div_iff₀ (by positivity : 0 < s^(n+1))).mp hi
  | succ l ih =>
    obtain ⟨C,hC,h⟩ := ih (n+1)
    refine ⟨((n:ℝ)+1)*C,by positivity,?_⟩
    intro T hT
    rw [transfer_derivative n l (by linarith),abs_neg,abs_mul,
      abs_of_pos (by positivity : 0 < (n:ℝ)+1),mul_assoc,
      show n+l.succ+1 = (n+1)+l+1 by omega]
    exact mul_le_mul_of_nonneg_left (h T hT) (by positivity)

theorem moment_derivative (l : ℕ) {T : ℝ} (hT : 1 < |T|) :
    HasDerivAt (moment 0 l) (moment 0 (l+1) T) T := by
  let J := Icc (-1:ℝ) 1
  have hop : IsOpen {u : ℝ | 1 < |u|} := isOpen_lt continuous_const continuous_abs
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hop.mem_nhds hT)
  let B := closedBall T r
  have hm : B ∈ 𝓝 T := closedBall_mem_nhds _ hr
  have h₀ : T ∈ B := mem_of_mem_nhds hm
  let F (u t : ℝ) := Poles.weight u 0 t * jet l t
  let G (u t : ℝ) := -(Poles.weight u 1 t * jet l t)
  have he : (∫ t in (-1:ℝ)..1, G T t) = moment 0 (l+1) T := by
    rw [transfer_derivative 0 l hT]
    simp only [G,intervalIntegral.integral_neg,Nat.cast_zero,zero_add,one_mul,moment]
  rw [← he]
  have hn (u : ℝ) (hu : u ∈ B) (t : ℝ) (ht : t ∈ J) : u-t ≠ 0 :=
    no_pole (hr' hu) ht
  have hF (u : ℝ) (hu : u ∈ B) : ContinuousOn (F u) J := by
    apply ContinuousOn.mul _ (jet_continuous l).continuousOn
    intro t ht
    exact (weight_derivative_both (hn u hu t ht) 0).continuousAt.continuousWithinAt
  have hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (B ×ˢ J) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => p.1 - p.2) (B ×ˢ J) :=
      (continuous_fst.sub continuous_snd).continuousOn
    exact (((hc.inv₀ (fun p hp => hn _ hp.1 _ hp.2)).pow 2).mul
      ((jet_continuous l).comp continuous_snd).continuousOn).neg
  have hG₀ : ContinuousOn (G T) J :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨h₀,ht⟩)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall T r).prod
    (isCompact_Icc : IsCompact J)).exists_bound_of_continuousOn hG
  have hu : [[(-1:ℝ),1]] = J := uIcc_of_le (by norm_num)
  have hv : Ι (-1:ℝ) 1 ⊆ J := by
    rw [uIoc_of_le (by norm_num)]
    exact Ioc_subset_Icc_self
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (x₀ := T) (s := B)
    (bound := fun _ => M) (μ := volume) (a := -1) (b := 1) hm ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [hm] with u hu'
    exact ((hF u hu').mono hv).aestronglyMeasurable measurableSet_uIoc
  · exact ContinuousOn.intervalIntegrable (by rw [hu]; exact hF T h₀)
  · exact (hG₀.mono hv).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards with t
    intro ht u hu'
    exact hM (u,t) ⟨hu',hv ht⟩
  · filter_upwards with t
    intro ht u hu'
    have h := ((hasDerivAt_id' u).sub_const t).inv (hn u hu' t (hv ht))
    simpa only [F,G,Poles.weight,zero_add,pow_one,one_add_one_eq_two,
      Pi.inv_def,neg_div,one_div,inv_pow,neg_mul] using h.mul_const (jet l t)

theorem principal_outer_jet (l k : ℕ) {T : ℝ} (hT : 1 < |T|) :
    iteratedDeriv k (Poles.principal l) T = moment 0 (l+k) T := by
  induction k generalizing T with
  | zero =>
    rw [iteratedDeriv_zero,Poles.principal,if_pos hT,Nat.add_zero]
    rfl
  | succ k ih =>
    have he : iteratedDeriv k (Poles.principal l) =ᶠ[𝓝 T] moment 0 (l+k) := by
      filter_upwards [(continuous_abs.tendsto T).eventually (Ioi_mem_nhds hT)] with t ht
      exact ih ht
    rw [iteratedDeriv_succ,he.deriv_eq,(moment_derivative (l+k) hT).deriv,Nat.add_succ]
    rfl

/-- Uniform in T. The exponent retains the k extra inverse powers gained by
differentiating before the polynomial is substituted. -/
theorem principal_weighted (l k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ,
      |iteratedDeriv k (Poles.principal l) T| * (1+|T|)^(l+k+1) ≤ C := by
  let m := l+k+1
  obtain ⟨C,hC,hc⟩ := moment_decay 0 (l+k)
  have hcont : Continuous (iteratedDeriv k (Poles.principal l)) :=
    (smooth_principal l).continuous_iteratedDeriv k
      (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (-2:ℝ) 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max (|M| * 3^m) (C*3^m),lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro T
  rcases le_total |T| 2 with ht | ht
  · apply le_trans _ (le_max_left _ _)
    have hb : |iteratedDeriv k (Poles.principal l) T| ≤ |M| :=
      (show |iteratedDeriv k (Poles.principal l) T| ≤ M from
        (by simpa only [Real.norm_eq_abs] using hM T (abs_le.mp ht))).trans (le_abs_self M)
    exact mul_le_mul hb (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (by positivity) (abs_nonneg M)
  · apply le_trans _ (le_max_right _ _)
    rw [principal_outer_jet l k (by linarith)]
    have hb : |moment 0 (l+k) T| * (|T|/2)^m ≤ C := by
      simpa only [Nat.zero_add] using hc T ht
    calc
      _ ≤ |moment 0 (l+k) T| * (|T|/2*3)^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (abs_nonneg _)
      _ = |moment 0 (l+k) T| * (|T|/2)^m * 3^m := by rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)

#print axioms no_pole
#print axioms weight_derivative_both
#print axioms transfer_derivative
#print axioms moment_decay
#print axioms moment_derivative
#print axioms principal_outer_jet
#print axioms principal_weighted
end Helmholtz.Concentration.Lines
end
