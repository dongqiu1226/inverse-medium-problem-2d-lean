import HourCAway
import HourFWeyl

/-! For two smooth factors with identically zero product one may
differentiate either factor separately and the resulting product is
still identically zero. This is a germ argument. It does not assume
that one and the same factor vanishes throughout the neighbourhood. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits

variable {x : Phase ℂ} {a b : Phase ℂ → ℝ} {l r : List (Phase ℂ)} {n : ℕ}

def SplitGerm (x : Phase ℂ) (a b : Phase ℂ → ℝ) (l r : List (Phase ℂ)) :=
  ∀ᶠ y in 𝓝 x, word l a y = 0 ∨ word r b y = 0

theorem SplitGerm.flip (h : SplitGerm x a b l r) : SplitGerm x b a r l :=
  h.mono fun _ hy => hy.symm

theorem SplitGerm.left (h : SplitGerm x a b l r) (hb : ContDiff ℝ ∞ b)
    (v : Phase ℂ) : SplitGerm x a b (v::l) r := by
  unfold SplitGerm at *
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  by_cases h₀ : word r b y = 0
  · exact Or.inr h₀
  have he : word l a =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hy,(word_smooth hb r).continuous.continuousAt.eventually_ne h₀]
      with z hz hn
    exact hz.resolve_right hn
  exact Or.inl (by rw [word]; dsimp only; rw [he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply])

def SplitAxes (x : Phase ℂ) (a b : Phase ℂ → ℝ) :=
  ∀ s i, SplitGerm x a b [tangentDir s i] [tangentDir (!s) i]

theorem SplitAxes.flip (h : SplitAxes x a b) : SplitAxes x b a := by
  intro s i
  simpa only [Bool.not_not] using (h (!s) i).flip

theorem SplitAxes.full (h : SplitAxes x a b) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hn : 0 < n) (s : Fin n → Bool) (v : Fin n → Fin 2) :
    SplitGerm x a b (dirs axes s v) (dirs axes (transpose s) v) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simpa only [dirs,List.ofFn_succ,List.ofFn_zero,transpose,tangentDir] using! h (s 0) (v 0)
    | succ n =>
      let s' := fun i : Fin (n+1) => s i.succ
      let v' := fun i : Fin (n+1) => v i.succ
      have e₁ : dirs axes s v = tangentDir (s 0) (v 0) :: dirs axes s' v' := by
        simp only [dirs,List.ofFn_succ,tangentDir,s',v']
      have e₂ : dirs axes (transpose s) v =
          tangentDir (!(s 0)) (v 0) :: dirs axes (transpose s') v' := by
        simp only [dirs,List.ofFn_succ,tangentDir,transpose,s',v']
        rfl
      rw [e₁,e₂]
      exact (((ih (by omega) s' v').left hb _).flip.left ha _).flip

theorem SplitAxes.zero (h : SplitAxes x a b) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hn : 0 < n) : weyl axes n a b x = 0 := by
  rw [weyl]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro v _
  apply Finset.sum_eq_zero
  intro s _
  have hh := h.full ha hb hn s v
  unfold SplitGerm at hh
  rw [orderedTerm]
  rcases hh.self_of_nhds with h₁|h₂
  · rw [h₁,mul_zero,zero_mul]
  rw [h₂,mul_zero]

end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
