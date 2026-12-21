import ScTubeLadder

/-!
Lemma 4.2, lines 874–889. One rejected pair of boxes.
The analytic inputs are instantaneous: a graph commutator,
a first symbol product, one-sided remainders and the sharp
lower bound. The differential inequality and its iteration
are conclusions. The constants in this module are independent
of the input vector.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {Λ σ h T K M : ℝ} {N : ℕ}
variable {U : ℝ → Op} {Q I B : Op} {a : ℕ → ℝ → Op}

def expense (K : ℝ) := 2*K*(1+K)
def ladderCost (K T : ℝ) (N : ℕ) := (1+2*T*expense K)^N * K^4

theorem ladder_nonneg (hk : 1 ≤ K) (ht : 0 ≤ T) (N : ℕ) :
    0 ≤ ladderCost K T N := by
  have hp : 0 < K := by linarith
  unfold ladderCost expense
  positivity

theorem micro_bounds (hh : 0 < h) (hu : h ≤ 1) :
    0 ≤ micro h ∧ micro h ≤ 1 :=
  ⟨Real.rpow_nonneg hh.le _,Real.rpow_le_one hh.le hu (by norm_num)⟩

theorem evolution_at_zero (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t)) (f : Signal) :
    U 0 f = f := by
  apply Φ.injective
  apply Lp.ext
  filter_upwards [ev 0 f] with ξ he
  simp [he,phase]

theorem layer_cost {G : Graph} (hp : PositiveSA G)
    (rep : ∀ x y, G x y ↔ spectralGraph Φ E x y)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (hh : 0 < h) (hu : h ≤ 1) (hk : 1 ≤ K) (ht : 0 ≤ T)
    (hI : ‖I‖ ≤ K) (band : ∀ x : Signal, InBand Φ E Λ (I x))
    (layers : ∀ j ≤ N, ∀ s ∈ Icc 0 T, ‖a j s‖ ≤ K)
    (initial : ∀ j < N, ‖(a j 0).comp I‖ ≤ K*micro h^N)
    (symbols : ∀ j < N, ∀ s ∈ Icc 0 T, ∃ b c D P : Op,
      HasDerivAt (fun t => (a j t).restrictScalars ℝ) (b.restrictScalars ℝ) s ∧
      CommutesOnGraph G σ h (a j s) c ∧ ‖b+c‖ ≤ K ∧
      ‖a j s - (a j s).comp (a (j+1) s)‖ ≤ K*micro h^N ∧
      ‖b+c - (b+c).comp (a (j+1) s)‖ ≤ K*micro h^N ∧
      ‖b+c-D‖ ≤ K*micro h ∧ ‖normProduction (a j s) D-P‖ ≤ K*micro h ∧
      ∀ x : Signal, (inner ℂ x (P x)).re ≤ K*micro h*‖x‖^2)
    (u : Signal) :
    ‖a 0 T (U T (I u))‖^2 ≤ ladderCost K T N * micro h^N * ‖u‖^2 := by
  have hK : 0 < K := by linarith
  have hC : 0 ≤ expense K := by unfold expense; positivity
  obtain ⟨hm,hm'⟩ := micro_bounds hh hu
  let F := fun (j : ℕ) (s : ℝ) => ‖a j s (U s (I u))‖^2
  let H := K^4 * ‖u‖^2
  have hH : 0 ≤ H := by unfold H; positivity
  have hv := energy_op_bound hI u
  have htop (s : ℝ) (hs : s ∈ Icc 0 T) : F N s ≤ H := by
    have hq := energy_op_bound (layers N le_rfl s hs) (U s (I u))
    rw [phase_preserves_norm ev] at hq
    refine (pow_le_pow_left₀ (norm_nonneg _) (hq.trans
      (mul_le_mul_of_nonneg_left hv hK.le)) 2).trans_eq ?_
    unfold H
    ring
  have hinit (j : ℕ) (hj : j < N) : F j 0 ≤ micro h^N * H := by
    unfold F
    rw [evolution_at_zero ev]
    have he : ‖a j 0 (I u)‖ ≤ K*micro h^N*‖u‖ := energy_op_bound (initial j hj) u
    have he' := pow_le_pow_left₀ (norm_nonneg _) he 2
    have hm'' : (micro h ^ N)^2 ≤ micro h ^ N := by
      rw [sq]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hm hm')
    have hk' : K^2 ≤ K^4 := by
      exact pow_le_pow_right₀ hk (by norm_num : (2:ℕ) ≤ 4)
    refine he'.trans ?_
    unfold H
    rw [mul_pow,mul_pow,show micro h^N * (K^4 * ‖u‖^2) =
      K^4 * micro h^N * ‖u‖^2 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hk' hm'' (sq_nonneg _) (by positivity)) (sq_nonneg _)


  have hder (j : ℕ) (hj : j < N) (s : ℝ) (hs : s ∈ Icc 0 T) :
      ∃ v, HasDerivAt (F j) v s ∧
        v ≤ expense K * (micro h * F (j+1) s + micro h^N * H) := by
    obtain ⟨b,c,D,P,ha,hc,hl,hα,hβ,hd,hsym,hg⟩ := symbols j hj s hs
    obtain ⟨v,hv',hv''⟩ := tube_differential hp rep ev clip hΛ ha hc
      (layers j hj.le s hs) hl (layers (j+1) hj s hs) hα hβ hd hsym hg (band u)
    have he : K*‖I u‖^2 ≤ H := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
        hK.le).trans ?_
      unfold H
      rw [mul_pow,← mul_assoc,show K*K^2=K^3 by ring]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hk (by norm_num : (3:ℕ) ≤ 4)) (sq_nonneg _)
    refine ⟨v,hv',hv''.trans ?_⟩
    have herr := mul_le_mul_of_nonneg_left he
      (show 0 ≤ expense K * micro h^N by positivity)
    unfold expense at herr
    unfold F expense
    linarith
  have hbott := tube_bottom hH hC ht hm hm' htop hinit hder
  refine hbott.trans_eq ?_
  unfold ladderCost H
  ring

theorem lower_power (hh : 0 < h) (hu : h ≤ 1) (hm : 0 ≤ M) (hN : 80*M ≤ (N:ℝ)) :
    micro h^N ≤ h^M := by
  have ht : h^M ≤ 1 := Real.rpow_le_one hh.le hu hm
  exact (micro_pow hh hu hN).trans (by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) ht)

theorem target_norm (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (hh : 0 < h) (hu : h ≤ 1) (hk : 1 ≤ K) (ht : 0 ≤ T)
    (hm : 0 ≤ M) (hN : 80*M ≤ (N:ℝ))
    (hI : ‖I‖ ≤ K) (hB : ‖B‖ ≤ K)
    (final : ‖B - B.comp (a 0 T)‖ ≤ K * micro h^N)
    (hcost : ∀ u : Signal,
      ‖a 0 T (U T (I u))‖^2 ≤ ladderCost K T N * micro h^N * ‖u‖^2) :
    ‖B.comp ((U T).comp I)‖ ≤
      (K*(ladderCost K T N + 1) + K^2) * h^M := by
  have hK : 0 < K := by linarith
  have hc := ladder_nonneg hk ht N
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have ht' := micro_lift hh hu hN hc (norm_nonneg _) (hcost u)
  have hu' := phase_preserves_norm ev (I u) T
  have he := energy_op_bound final (U T (I u))
  rw [hu',ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply] at he
  have hl := energy_op_bound hB (a 0 T (U T (I u)))
  have hn := he.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (lower_power hh hu hm hN) hK.le)
    (energy_op_bound hI u) (norm_nonneg _) (by positivity))
  have hb := hl.trans (mul_le_mul_of_nonneg_left ht' hK.le)
  change ‖B (U T (I u))‖ ≤ _
  refine (norm_le_norm_sub_add _ (B (a 0 T (U T (I u))))).trans
    ((add_le_add hn hb).trans_eq ?_)
  ring

#print axioms ladder_nonneg
#print axioms micro_bounds
#print axioms evolution_at_zero
#print axioms layer_cost
#print axioms lower_power
#print axioms target_norm

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
