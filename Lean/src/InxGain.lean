import InxQuotient

/-!
Paper 2350–2360. A derivative hitting the left symbol costs h, the
scaled commutator costs h/μ. Both remainders gain a full inverse
power of N uniformly on the continuous band, with the same l.
-/
noncomputable section

namespace Helmholtz.Instability.OffAxis
variable {S I : Type*} [AddCommGroup S] [Module ℝ S]
  {p : Jets S I} {J l s : ℕ} {u : Family S}

abbrev Action (S : Type*) [AddCommGroup S] := Family S →+ Family S

def scaleSymbol (r : ℕ → ℝ → ℝ) : Action S where
  toFun u N k := r N k • u N k
  map_zero' := by funext N k; simp
  map_add' _ _ := by funext N k; exact smul_add _ _ _

def Stable (p : Jets S I) (J : ℕ) (T : Action S) : Prop :=
  ∀ l s : ℕ, ∀ u : Family S, Grade p J l s u → Grade p J l s (T u)

theorem scale_grade {r : ℕ → ℝ → ℝ} (h : Grade p J l s u) {a b : ℕ}
    (hscale : ∀ N : ℕ, 1 ≤ N → ∀ k : ℝ, Band J N k →
      |r N k| * cost l s N k ≤ cost a b N k) :
    Grade p J a b (scaleSymbol r u) := by
  intro t
  obtain ⟨C,M,hC,hM⟩ := h t
  refine ⟨C,M,hC,?_⟩
  intro N hn hN k hk i hi j hj
  change ‖p.value i j (r N k • u N k)‖ ≤ _
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |r N k| * (C*cost l s N k) :=
      mul_le_mul_of_nonneg_left (hM N hn hN k hk i hi j hj) (abs_nonneg _)
    _ = C * (|r N k| * cost l s N k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hscale N hN k hk) hC

def restore : Action S := scaleSymbol (fun N k ↦ (shift N k)⁻¹)

theorem restore_order (hJ : 0 < J) (h : Grade p J l s u) :
    Grade p J (l+1) s (restore u) := by
  refine scale_grade h ?_
  intro N hN k hk
  have he := two_scale hN hk hJ
  rw [abs_of_pos (inv_pos.mpr he.1)]
  refine (mul_le_mul_of_nonneg_right he.2.2.2.1 (cost_pos hN hk l s).le).trans_eq ?_
  rw [cost,cost,pow_succ']
  ring

theorem inverse_gain {r : ℕ → ℝ → ℝ}
    (hr : ∀ N : ℕ, 1 ≤ N → ∀ k : ℝ, Band J N k → |r N k| ≤ (N:ℝ)⁻¹)
    (h : Grade p J l s u) : Grade p J l (s+1) (scaleSymbol r u) := by
  refine scale_grade h ?_
  intro N hN k hk
  rw [cost_succ,div_eq_mul_inv,mul_comm (cost l s N k)]
  exact mul_le_mul_of_nonneg_right (hr N hN k hk) (cost_pos hN hk l s).le

def rest (T U : Action S) : Action S :=
  (scaleSymbol (fun _ k ↦ k⁻¹)).comp T +
  (scaleSymbol (fun N k ↦ k⁻¹ / shift N k)).comp U

theorem rest_gain {T U : Action S} (hJ : 0 < J) (hT : Stable p J T)
    (hU : Stable p J U) (h : Grade p J l s u) :
    Grade p J l (s+1) (rest T U u) := by
  apply Grade.add (u := scaleSymbol (fun _ k ↦ k⁻¹) (T u))
    (v := scaleSymbol (fun N k ↦ k⁻¹ / shift N k) (U u))
  · refine inverse_gain ?_ (hT l s u h)
    intro N hN k hk
    obtain ⟨hn,_,hp⟩ := band_data hN hk
    have he : (N:ℝ) ≤ k :=
      (by nlinarith : (N:ℝ) ≤ (N:ℝ)^2).trans hk.1
    rw [abs_of_pos (inv_pos.mpr hp)]
    simpa only [one_div] using one_div_le_one_div_of_le (zero_lt_one.trans_le hn) he
  · refine inverse_gain ?_ (hU l s u h)
    intro N hN k hk
    rw [(two_scale hN hk hJ).2.2.2.2,abs_of_nonneg (by positivity)]

#print axioms scale_grade
#print axioms restore_order
#print axioms inverse_gain
#print axioms rest_gain

end Helmholtz.Instability.OffAxis
end
