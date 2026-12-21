import ScRejectedPair

/-!
Lemma 4.2, lines 843–853, 874–891. Exact spectral time
steps and a uniform passage from localized estimates to a
physical operator-norm bound on the bounded time interval.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {σ h : ℝ} {U : ℝ → Op}

theorem spectral_step (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (t s : ℝ) (x : Signal) : U (t+s) x = U t (U s x) := by
  apply Φ.injective
  apply Lp.ext
  filter_upwards [ev (t+s) x,ev t (U s x),ev s x] with ξ ha hb hc
  rw [ha,hb,hc,← mul_assoc]
  congr 1
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem spectral_norm_one (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t)) (s : ℝ) :
    ‖U s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro u
  rw [phase_preserves_norm ev,one_mul]

def sampled (U : ℝ → Op) (I : Op) (T : ℝ) (L j : ℕ) :=
  (U ((j:ℝ)*(T/L))).comp I

theorem sample_zero (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (I : Op) (T : ℝ) (L : ℕ) : sampled U I T L 0 = I := by
  ext x : 1
  simp [sampled,evolution_at_zero ev]

theorem sample_step (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (I : Op) (T : ℝ) (L j : ℕ) :
    sampled U I T L (j+1) = (U (T/L)).comp (sampled U I T L j) := by
  ext x : 1
  rw [sampled,sampled,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,← spectral_step ev]
  push_cast
  congr 2
  ring

theorem sample_end (U : ℝ → Op) (I : Op) (T : ℝ) {L : ℕ} (hl : 0 < L) :
    sampled U I T L L = (U T).comp I := by
  have hL : (L:ℝ) ≠ 0 := by positivity
  rw [sampled,show (L:ℝ)*(T/L) = T by field_simp]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [CompleteSpace V] [ProperSpace V] {ι : Type*} [Fintype ι]
variable {Y : V → V} {A B : Set V} {D T d ε K M : ℝ}

theorem steps_uniform (ht : T ≤ D) (hd : 0 < d) : steps T d ≤ steps D d :=
  max_le_max le_rfl (Nat.ceil_mono (div_le_div_of_nonneg_right ht hd.le))

def boxCost (ι : Type*) [Fintype ι] (K D d : ℝ) :=
  K * growth ι K ^ (steps D d + 1)

theorem separated_spectral (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (empty : ¬Nonempty (Chain Y A B D d ε)) (hd : 0 < d)
    (ht : T ∈ Icc 0 D) (center : ι → V)
    (hb : ∀ i, ‖center i‖ ≤ D) (hy : ∀ i, ‖Y (center i)‖ ≤ D)
    {I O : Op} {R : ι → Op} {η : ℝ} (hk : 1 ≤ K) (he : 0 ≤ η)
    (hI : ‖I‖ ≤ K) (hR : ∀ i, ‖R i‖ ≤ K) (hO : ‖O‖ ≤ K)
    (hstart : ∀ i, center i ∉ A → ‖(R i).comp I‖ ≤ η)
    (hedge : ∀ i j, discardDist d ε <
      ‖center i - center j + (T/(steps T d:ℝ)) • Y (center j)‖ →
        ‖(R j).comp ((U (T/steps T d)).comp (R i))‖ ≤ η)
    (hstop : ∀ i, center i ∉ B → ‖O.comp (R i)‖ ≤ η)
    (hlocal : ∀ s ∈ Icc 0 T,
      ‖(U s).comp I - (boxes R).comp ((U s).comp I)‖ ≤ η) :
    ‖O.comp ((U T).comp I)‖ ≤ boxCost ι K D d * η := by
  have hn := steps_positive T d
  have hbound (j : ℕ) (hj : j ≤ steps T d) :
      ‖sampled U I T (steps T d) j -
        (boxes R).comp (sampled U I T (steps T d) j)‖ ≤ η := by
    have ht' := ht.1
    have hl : 0 < (steps T d:ℝ) := by exact_mod_cast hn
    refine hlocal ((j:ℝ)*(T/steps T d)) ⟨by positivity,?_⟩
    have hj' : (j:ℝ) ≤ (steps T d:ℝ) := by exact_mod_cast hj
    refine (mul_le_mul_of_nonneg_right hj' (by positivity :
      0 ≤ T / (steps T d:ℝ))).trans_eq ?_
    field_simp
  have hx := separated_boxes empty hd ht center hb hy hk he
    (spectral_norm_one ev _) hI hR hO hstart hedge hstop
    (sampled U I T (steps T d)) (sample_zero ev _ _ _)
    (fun j _ ↦ sample_step ev _ _ _ _) hbound
  rw [sample_end _ _ _ hn] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (growth_one ι hk)
      (Nat.add_le_add_right (steps_uniform ht.2 hd) 1)) (by linarith)) he)

#print axioms spectral_step
#print axioms spectral_norm_one
#print axioms sample_zero
#print axioms sample_step
#print axioms sample_end
#print axioms steps_uniform
#print axioms separated_spectral

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
