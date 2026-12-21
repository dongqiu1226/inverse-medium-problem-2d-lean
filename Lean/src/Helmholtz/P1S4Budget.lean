import Helmholtz.P1S4Mass
import Helmholtz.Interfaces

/-! Lemma 4.7, C. Derivative budgets for positive coefficients and
compactly supported cutoffs. Constants are uniform over all spatial
points and all derivative orders up to an arbitrary fixed number. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.Interfaces
open scoped ContDiff SchwartzMap
namespace Helmholtz.P1S4Budget

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Budget (g : ℝ → Plane → E) : Prop :=
  (∀ᶠ h in 𝓝[>] (0:ℝ), ContDiff ℝ ∞ (g h)) ∧
  ∀ j : ℕ, 1 ≤ j → ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ x, ‖iteratedFDeriv ℝ j (g h) x‖ ≤ A * h^(-(39/40:ℝ)*(j:ℝ))

theorem smooth {m : ℝ → Plane → ℝ} (hm : Smoothing m) : Budget m := by
  obtain ⟨_,_,_,_,h₁⟩ := hm.1
  refine ⟨h₁.mono fun _ h => h.1,?_⟩
  intro j hj
  obtain ⟨C,hC,h₂⟩ := hm.2.2 j hj
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)),h₂] with h hh h₃ h₄ x
  have hp : 0 < h := hh
  exact (h₄ x).trans (mul_le_mul (le_max_right _ _)
    (Real.rpow_le_rpow_of_exponent_ge hp (show h < 1 from h₃).le (by linarith))
    (by positivity) (zero_le_one.trans (le_max_left _ _)))

theorem cutoff (θ : 𝓢(Plane,ℂ)) : Budget (fun _ => θ) := by
  refine ⟨Eventually.of_forall fun _ => θ.smooth',?_⟩
  intro j hj
  obtain ⟨C,_,hC⟩ := θ.decay 0 j
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h hh h₃ x
  have hp : 0 < h := hh
  have hx : ‖iteratedFDeriv ℝ j θ x‖ ≤ C := by simpa using hC x
  refine (hx.trans (le_max_right _ _)).trans (le_mul_of_one_le_right
    (zero_le_one.trans (le_max_left _ _)) ?_)
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp (show h < 1 from h₃).le (by
    have : 0 ≤ (j:ℝ) := by positivity
    linarith)

theorem Budget.prod {g : ℝ → Plane → E} {u : ℝ → Plane → F}
    (hg : Budget g) (hu : Budget u) :
    Budget (fun h x => (g h x,u h x)) := by
  constructor
  · filter_upwards [hg.1,hu.1] with h h₁ h₂
    exact h₁.prodMk h₂
  intro j hj
  obtain ⟨A,hA,h₁⟩ := hg.2 j hj
  obtain ⟨B,_,h₂⟩ := hu.2 j hj
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [self_mem_nhdsWithin,hg.1,hu.1,h₁,h₂] with h hh h₃ h₄ h₅ h₆ x
  have hp : 0 < h := hh
  rw [iteratedFDeriv_prodMk (h₃.contDiffAt (x:=x)) h₄.contDiffAt (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le ((h₅ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    ((h₆ x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

theorem Budget.uniform {g : ℝ → Plane → E} (hg : Budget g) (N : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x j, 1 ≤ j → j ≤ N →
      ‖iteratedFDeriv ℝ j (g h) x‖ ≤ (A * h^(-(39/40:ℝ)))^j := by
  induction N with
  | zero =>
    exact ⟨1,le_rfl,Eventually.of_forall fun _ _ _ hj hj' => by omega⟩
  | succ n ih =>
    obtain ⟨A,hA,h₁⟩ := ih
    obtain ⟨B,hB,h₂⟩ := hg.2 (n+1) (Nat.succ_pos _)
    refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
    filter_upwards [self_mem_nhdsWithin,h₁,h₂] with h hh h₃ h₄ x j hj hj'
    have hp : 0 < h := hh
    have ha := zero_le_one.trans hA
    have hb := zero_le_one.trans hB
    rcases Nat.eq_or_lt_of_le hj' with he|hlt
    · subst j
      rw [mul_pow,← Real.rpow_mul_natCast hp.le]
      exact (h₄ x).trans (mul_le_mul_of_nonneg_right
        ((le_self_pow₀ hB (by omega : n+1 ≠ 0)).trans
          (pow_le_pow_left₀ hb (le_max_right _ _) _)) (by positivity))
    · exact (h₃ x j hj (by omega)).trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) _)

#print axioms smooth
#print axioms cutoff
#print axioms Budget.prod
#print axioms Budget.uniform
end Helmholtz.P1S4Budget
end
