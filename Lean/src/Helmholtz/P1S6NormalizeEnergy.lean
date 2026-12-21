import Helmholtz.P1S6Principal
import Helmholtz.P1S6Divide

/-! Lemma 6.3, lines 2513–2555. Class C. Normalize the energy at the point of differentiation, so that only reciprocal derivatives on [-1,1] enter the estimate. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter
open scoped Topology

theorem divide_scale (s : ℝ) :
    ∃ c : ℝ, |c| = (max 1 |s|)⁻¹ ∧ |c • s| ≤ 1 ∧
      divide =ᶠ[𝓝 s] (fun y => c • divide (c • y)) := by
  rcases le_or_gt |s| 1 with h|h
  · exact ⟨1,by simp [max_eq_left h],by simpa using h,by simp⟩
  have hp : s ≠ 0 := abs_pos.mp (by linarith)
  exact ⟨s⁻¹,by rw [abs_inv,max_eq_right h.le],by
    rw [smul_eq_mul,inv_mul_cancel₀ hp];norm_num,divide_local h⟩

theorem divide_compact (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ i ≤ n, ∀ s : ℝ, |s| ≤ 1 →
      ‖iteratedFDeriv ℝ i divide s‖ ≤ A := by
  have hb (i : ℕ) : ∃ C : ℝ, ∀ s : ℝ, |s| ≤ 1 → ‖iteratedFDeriv ℝ i divide s‖ ≤ C := by
    have hc := (contDiff_infty.mp divide_smooth i).continuous_iteratedFDeriv le_rfl
    obtain ⟨C,h⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn hc.continuousOn
    exact ⟨C,fun s hs => h s (abs_le.mp hs)⟩
  choose c h using hb
  obtain ⟨C,hC⟩ := ((Finset.range (n+1)).finite_toSet.image c).bddAbove
  refine ⟨max 1 C,le_max_left _ _,fun i hi s hs => (h i s hs).trans ?_⟩
  exact (hC (show c i ∈ c '' (Finset.range (n+1) : Set ℕ) from
    ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)).trans (le_max_right _ _)

omit [FiniteDimensional ℝ E] in
theorem normalize_energy {N c : ℝ} (hn : 1 ≤ N) (n : ℕ) (x : Phase E)
    (he : divide =ᶠ[𝓝 (M.p N x)] (fun y => c • divide (c • y))) :
    ‖iteratedFDeriv ℝ n (divide ∘ M.p N) x‖ =
      |c| * ‖iteratedFDeriv ℝ n (divide ∘ (c • M.p N)) x‖ := by
  have hg : divide ∘ M.p N =ᶠ[𝓝 x] (c • (divide ∘ (c • M.p N))) :=
    (M.p_smooth hn).continuous.continuousAt.eventually he
  have hh : ContDiff ℝ ∞ (divide ∘ (c • M.p N)) :=
    divide_smooth.comp ((M.p_smooth hn).const_smul c)
  rw [(hg.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (contDiff_infty.mp hh n).contDiffAt,norm_smul,Real.norm_eq_abs]

#print axioms divide_scale
#print axioms divide_compact
#print axioms normalize_energy
end Model
end Helmholtz.Instability.P1Flow

