import Helmholtz.PaperIteration

/-!
Paper Lemma 4.9, lines 1253–1271. Classification C.
Uniform elimination for a family indexed by ι. The ordered approximation is
allowed to depend on the requested order and to exist only at the individual
scale and parameter in question. A single leading constant works for all of them.
-/
noncomputable section
namespace Helmholtz.Nontrapping
open MeasureTheory Metric Helmholtz2D.FiniteIteration

variable {q L : ℕ}

/-- Paper Lemma 4.9, lines 1266–1271. Classification C.
Only a finite set of scales is needed. The pointwise error must be at most
one to keep the leading bound free of its order and prefactor. -/
theorem finite_supported_bound (σ : Fin q → ℝ)
    {R γ B ε : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hε : 0 ≤ ε) (he : ε ≤ 1)
    (w : Plane → ℝ) (hw : ContinuousOn w (closedBall (0 : Plane) R))
    (gap : ∀ x ∈ closedBall (0 : Plane) R, ∀ y ∈ closedBall (0 : Plane) R,
      w x - w y < (L : ℝ)*γ)
    (A : ℝ → Fin q → Signal →L[ℂ] Signal) (u g : ℝ → Signal)
    (eqn : ∀ s ∈ scales σ L, u s = g s - ∑ j : Fin q, A s j (u (σ j * s)))
    (bd : ∀ s ∈ scales σ L, ∀ j, ‖A s j‖ ≤ B)
    (near : ∀ s ∈ scales σ L, ∀ j, ∃ T : Signal →L[ℂ] Signal,
      ‖A s j - T‖ ≤ ε ∧ ∃ K : PlaneKernel,
        RepresentsKernel K T ∧ Distribution.dsupport K ⊆ orderedRegion R w γ) :
    let F := factor ((q : ℝ)*(B+1)) L
    ∃ r ∈ scales σ L, (∀ t ∈ scales σ L, ‖u t‖ ≤ ‖u r‖) ∧
      ‖u 1‖ ≤ F * (∑ s ∈ scales σ L, ‖g s‖) + F * q * ε * ‖u r‖ := by
  classical
  let T : ℝ → Fin q → Signal →L[ℂ] Signal := fun s j =>
    if h : s ∈ scales σ L then Classical.choose (near s h j) else 0
  have spec (s : ℝ) (hs : s ∈ scales σ L) (j : Fin q) :
      ‖A s j - T s j‖ ≤ ε ∧ ∃ K : PlaneKernel, RepresentsKernel K (T s j) ∧
        Distribution.dsupport K ⊆ orderedRegion R w γ := by
    dsimp only [T]
    rw [dif_pos hs]
    exact Classical.choose_spec (near s hs j)
  have ne : (closedBall (0 : Plane) R).Nonempty := ⟨0, mem_closedBall_self hR.le⟩
  have compact := isCompact_closedBall (0 : Plane) R
  obtain ⟨a, ha, hmin⟩ := compact.exists_isMinOn ne hw
  obtain ⟨b, hb, hmax⟩ := compact.exists_isMaxOn ne hw
  have width := gap b hb a ha
  have hab : w a ≤ w b := hmin hb
  have hl : (0 : ℝ) < L := by
    by_contra! h
    have hz : (L : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hz, zero_mul] at width
    linarith
  obtain ⟨v, hv, heq, hvb⟩ := extend_weight isClosed_closedBall hw hab
    (fun _ hx => ⟨hmin hx, hmax hx⟩)
  obtain ⟨η, hη, hηγ⟩ := exists_between ((div_lt_iff₀ hl).mpr
    (show w b - w a < γ * L by rwa [mul_comm γ]))
  have hwidth : w b - w a < (L : ℝ) * η := by
    rw [mul_comm]
    exact (div_lt_iff₀ hl).mp hη
  refine finite_iteration σ (fun s j => (-T s j).toLinearMap.toAddMonoidHom)
    (fun s j => (T s j - A s j).toLinearMap.toAddMonoidHom) u g (level v)
    (add_nonneg hB zero_le_one) hε (level_top fun x => (hvb x).2)
    (level_bottom fun x => (hvb x).1) ?_ hwidth ?_ ?_ ?_
  · intro s hs j
    obtain ⟨K, hrep, hsupp⟩ := (spec s hs j).2
    exact tensor_shift (from_dsupport hrep hsupp) hv heq hηγ
  · intro s hs
    rw [eqn s hs, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    apply congrArg (g s + ·)
    refine Finset.sum_congr rfl ?_
    intro j _
    change -(A s j (u (σ j * s))) =
      -(T s j (u (σ j * s))) + (T s j (u (σ j * s)) - A s j (u (σ j * s)))
    abel
  · intro s hs j x
    have hT : ‖T s j‖ ≤ B+1 := by
      calc
        _ = ‖(T s j - A s j) + A s j‖ := by rw [sub_add_cancel]
        _ ≤ ‖T s j - A s j‖ + ‖A s j‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_sub_rev, add_comm B]
          exact add_le_add ((spec s hs j).1.trans he) (bd s hs j)
    change ‖-(T s j x)‖ ≤ _
    rw [norm_neg]
    exact ((T s j).le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  · intro s hs j x
    have hE : ‖T s j - A s j‖ ≤ ε := by rw [norm_sub_rev]; exact (spec s hs j).1
    exact ((T s j - A s j).le_opNorm x).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))

/-- Paper Lemma 4.9, lines 1253–1271. Classification C.
Finite iteration with all parameters quantified. The family can have
different continuous escape functions. The length and scale ratios are common.
No uniform modulus of continuity and no lower bound on the slack are used. -/
theorem uniform_kernel_iteration {ι : Type*} [Nonempty ι]
    (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (A : ι → ℝ → Fin q → Signal →L[ℂ] Signal) (u g : ι → ℝ → Signal)
    {R γ d B : ℝ} (hR : 0 < R) (hγ : 0 < γ) (hd : 0 < d) (hB : 0 ≤ B)
    (w : ι → Plane → ℝ) (hw : ∀ i, ContinuousOn (w i) (closedBall (0 : Plane) R))
    (gap : ∀ i, ∀ x ∈ closedBall (0 : Plane) R, ∀ y ∈ closedBall (0 : Plane) R,
      w i x - w i y < (L : ℝ)*γ)
    (eqn : ∀ i, ∀ k : ℝ, 0 < k → k < d →
      u i k = g i k - ∑ j : Fin q, A i k j (u i (σ j * k)))
    (bd : ∀ i, ∀ k : ℝ, 0 < k → k < d → ∀ j, ‖A i k j‖ ≤ B)
    (rapid : ∀ p : ℝ, 0 < p → ∃ c r : ℝ, 0 ≤ c ∧ 0 < r ∧
      ∀ i, ∀ k : ℝ, 0 < k → k < r → ∀ j, ∃ T : Signal →L[ℂ] Signal,
        ‖A i k j - T‖ ≤ c * k ^ p ∧ ∃ K : PlaneKernel,
          RepresentsKernel K T ∧ Distribution.dsupport K ⊆ orderedRegion R (w i) γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < h₀ →
        ∃ r ∈ scales σ L, (∀ s ∈ scales σ L, ‖u i (s*h)‖ ≤ ‖u i (r*h)‖) ∧
          ‖u i h‖ ≤ C * (∑ s ∈ scales σ L, ‖g i (s*h)‖) + C' * h ^ M * ‖u i (r*h)‖ := by
  let F := factor ((q : ℝ)*(B+1)) L
  have hF : 0 ≤ F := factor_nonneg (by positivity) _
  refine ⟨F+1, by positivity, ?_⟩
  intro M hM
  let p := max M 1
  have hp : 0 < p := hM.trans_le (le_max_left _ _)
  obtain ⟨c, r, hc, hr, appr⟩ := rapid p hp
  let δ := min d (min r (min 1 (1 / (c+1))))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨D, hD, shrink⟩ := shrink_scales σ hσ L hδ
  refine ⟨F*q*(c*D^M)+1, min (δ/D) (1/D), by positivity, by positivity, ?_⟩
  intro i h hh hh'
  obtain ⟨hsmall,hD1⟩ := lt_min_iff.mp hh'
  have hDh : D*h < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hD).mp hD1
  have dom (s : ℝ) (hs : s ∈ scales σ L) :
      0 < s*h ∧ s*h < d ∧ s*h < r ∧ s ≤ D := by
    obtain ⟨hs₁, hs₂, hs₃⟩ := shrink h hh hsmall s hs
    have h₁ := lt_min_iff.mp hs₂
    exact ⟨hs₁,h₁.1,(lt_min_iff.mp h₁.2).1,hs₃⟩
  let ε := c * (D*h) ^ p
  have hε : 0 ≤ ε := by unfold ε; positivity
  have he : ε ≤ 1 := by
    have hδ' : D*h < δ := by rw [mul_comm]; exact (lt_div_iff₀ hD).mp hsmall
    have hcut : D*h < 1 / (c+1) := hδ'.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpow : (D*h)^p ≤ D*h := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (mul_pos hD hh) hDh.le (show 1 ≤ p from le_max_right _ _)
    refine (mul_le_mul_of_nonneg_left hpow hc).trans ?_
    have ht := (lt_div_iff₀ (by positivity : 0 < c+1)).mp hcut
    nlinarith only [ht, mul_pos hD hh]
  have hn (s : ℝ) (hs : s ∈ scales σ L) (j : Fin q) :
      ∃ T : Signal →L[ℂ] Signal, ‖A i (s*h) j - T‖ ≤ ε ∧ ∃ K : PlaneKernel,
        RepresentsKernel K T ∧ Distribution.dsupport K ⊆ orderedRegion R (w i) γ := by
    obtain ⟨hs₀, _, hsr, hsD⟩ := dom s hs
    obtain ⟨T,hT,hK⟩ := appr i _ hs₀ hsr j
    exact ⟨T,hT.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs₀.le
      (mul_le_mul_of_nonneg_right hsD hh.le) hp.le) hc), hK⟩
  obtain ⟨a,ha,ha',hb⟩ := finite_supported_bound σ hR hB hε he (w i) (hw i) (gap i)
    (fun s => A i (s*h)) (fun s => u i (s*h)) (fun s => g i (s*h))
    (fun s hs => by
      obtain ⟨h₁,h₂,_⟩ := dom s hs
      simpa only [mul_assoc] using eqn i _ h₁ h₂)
    (fun s hs => bd i _ (dom s hs).1 (dom s hs).2.1) hn
  refine ⟨a,ha,ha',?_⟩
  simp only [one_mul] at hb
  have hεM : ε ≤ c*D^M*h^M := by
    rw [mul_assoc, ← Real.mul_rpow hD.le hh.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
      (mul_pos hD hh) hDh.le (show M ≤ p from le_max_left _ _)) hc
  refine hb.trans (add_le_add (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) ?_)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    F*q*ε ≤ F*q*(c*D^M*h^M) := mul_le_mul_of_nonneg_left hεM (by positivity)
    _ = F*q*(c*D^M)*h^M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

#print axioms finite_supported_bound
#print axioms uniform_kernel_iteration
end Helmholtz.Nontrapping
end
