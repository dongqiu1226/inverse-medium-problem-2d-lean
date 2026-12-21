import NearField

/- A quantitative C¹ neighborhood of the nontrapping family. The
choice of η precedes the perturbed C¹,¹ bound D, so D may vary with
the smoothing parameter. The extra radius 1 accounts for displacement. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {m n : Plane → ℝ} {C D R T : ℝ}

def tolerance (C T : ℝ) :=
  min (1/(2*C)) (1 / (2*(C+loss (2*C))*Real.exp (rate C*|T|)))

theorem tolerance_pos (h : 0 < C) (T : ℝ) : 0 < tolerance C T := by
  have hp := loss_pos (show 0 ≤ 2*C by positivity)
  unfold tolerance
  exact lt_min (by positivity) (by positivity)

theorem follow_reference (hm : Coefficient m C) (hn : Coefficient n D)
    (h : C1Close m n (tolerance C T))
    {Y Q : ℝ → Plane} (hy : solves n Y Q) (he : energy n Y Q 0 = 1) :
    ∃ X P : ℝ → Plane, X 0 = Y 0 ∧ solves m X P ∧ energy m X P 0 = 1 ∧
      ‖X T-Y T‖ ≤ 1 := by
  let δ := tolerance C T
  have hp := hm.cp
  have hd : 0 < δ := tolerance_pos hp T
  have ht : δ ≤ 1/(2*C) := min_le_left _ _
  have hv := momentum_square hn.diff hn.pos hy he 0
  obtain ⟨q,hq,hp'⟩ := match_momentum hm hn hd.le h hv
  obtain ⟨X,P,hx,hp₀,hsol,hE⟩ := hamilton_exists hm (Y 0) q hq
  refine ⟨X,P,hx,hsol,hE 0,?_⟩
  have h₀ : ‖(X 0,P 0)-(Y 0,Q 0)‖ ≤ C*δ := by
    rw [Prod.norm_def,hx,hp₀]
    apply max_le
    · change ‖Y 0-Y 0‖ ≤ C*δ
      rw [sub_self,norm_zero]
      positivity
    exact hp'
  have hs := one_sided_comparison hm hn hd.le ht h hsol hy (hE 0) he T
  have h₁ : ‖X T-Y T‖ ≤ ‖(X T,P T)-(Y T,Q T)‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  apply (h₁.trans hs).trans
  let E := Real.exp (rate C*|T|)
  have hE' : 0 < E := Real.exp_pos _
  have hl := loss_pos (show 0 ≤ 2*C by positivity)
  have hu : δ ≤ 1/(2*(C+loss (2*C))*E) := min_le_right _ _
  have hsmall := (le_div_iff₀ (by positivity : 0 < 2*(C+loss (2*C))*E)).mp hu
  change 2*(‖(X 0,P 0)-(Y 0,Q 0)‖+loss (2*C)*δ)*E ≤ 1
  linarith [mul_le_mul_of_nonneg_right h₀ hE'.le]

theorem one_crossing (hm : Coefficient m C) (hn : Coefficient n D)
    (hf : flatOutside n R) (ht : 0 < T)
    (h : C1Close m n (tolerance C T))
    (ho : ∀ X P : ℝ → Plane, solves m X P → energy m X P 0 = 1 →
       ‖X 0‖ ≤ R+1 → R+1 < ‖X T‖)
    {Y Q : ℝ → Plane} (hy : solves n Y Q) (he : energy n Y Q 0 = 1)
    (hs : ‖Y 0‖ ≤ R) {s : ℝ} (hs' : T ≤ s) : R < ‖Y s‖ := by
  obtain ⟨X,P,hx,hsol,hE,hb⟩ := follow_reference hm hn h hy he
  have hX := ho X P hsol hE (by rw [hx]; linarith)
  by_contra! hbad
  have hY := ball_segment hn hf hy he hs hbad T ⟨ht.le,hs'⟩
  linarith [norm_sub_norm_le (X T) (Y T)]

/-- A single tolerance and a single time work for both signs of time.
The coefficients in the base family are compared in C¹. -/
theorem robust_escape {S : Set (Plane → ℝ)} (hc : compactC1 S)
    (hm : ∀ m ∈ S, Coefficient m C) (hf : ∀ m ∈ S, flatOutside m (R+1))
    (hl : ∀ m ∈ S, leaves m (R+1)) (hne : S.Nonempty) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧
    ∀ m ∈ S, ∀ n : Plane → ℝ, ∀ D : ℝ, Coefficient n D → flatOutside n R →
      C1Close m n η → ∀ Y Q : ℝ → Plane, solves n Y Q → ∀ a b : ℝ,
      energy n Y Q a = 1 → ‖Y a‖ ≤ R → T ≤ |b-a| → R < ‖Y b‖ := by
  obtain ⟨T,ht,hT⟩ := uniform_no_return hc hm hf hl
  obtain ⟨m₀,hm₀⟩ := hne
  refine ⟨T,tolerance C T,ht,tolerance_pos (hm m₀ hm₀).cp T,?_⟩
  intro m hm' n D hn hflat h Y Q hy a b he ha hab
  have ho (X P : ℝ → Plane) (hs : solves m X P) (hE : energy m X P 0 = 1)
      (hx : ‖X 0‖ ≤ R+1) : R+1 < ‖X T‖ :=
    hT m hm' X P hs 0 T hE hx (by rw [sub_zero,abs_of_pos ht])
  have hE (s : ℝ) : energy n Y Q s = 1 :=
    (energy_conserved hn.diff hn.pos hy a s).trans he
  have hg (u v : ℝ) (hu : ‖Y u‖ ≤ R) (hv : T ≤ v-u) : R < ‖Y v‖ := by
    have he' : energy n (fun t => Y (t+u)) (fun t => Q (t+u)) 0 = 1 := by
      simpa only [energy,zero_add] using hE u
    simpa only [sub_add_cancel] using one_crossing (hm m hm') hn hflat ht h ho
      (hy.translate u) he' (by simpa only [zero_add] using hu) hv
  rcases le_total a b with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')] at hab
    exact hg a b ha hab
  · rw [abs_of_nonpos (sub_nonpos.mpr h')] at hab
    by_contra! hb
    exact (not_lt_of_ge ha) (hg b a hb (by linarith))

#print axioms tolerance_pos
#print axioms follow_reference
#print axioms one_crossing
#print axioms robust_escape
end Helmholtz.Concentration.Virial
end
