import Helmholtz.P1S4ActualKernel
import Helmholtz.P1S4Sandwich

/-! Lemma 4.2, lines 895–898, C. The complex Riesz map is
real-linear. Neither scalar restriction nor either projection
causes a loss of derivative or a loss of powers of h. -/
noncomputable section
open ContinuousLinearMap Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Sandwich
open scoped ContDiff
namespace Helmholtz.P1S4Embed

def dual : State →L[ℝ] Row := by
  let F : State →ₗ[ℝ] Row :=
    { toFun := fun u => (innerSL ℂ u).restrictScalars ℝ
      map_add' := by
        intro u v
        ext w : 1
        change inner ℂ (u+v) w = inner ℂ u w + inner ℂ v w
        rw [inner_add_left]
      map_smul' := by
        intro r u
        ext v : 1
        change inner ℂ (r • u) v = r • inner ℂ u v
        rw [← algebraMap_smul ℂ r u]
        exact inner_smul_real_left (𝕜:=ℂ) u v r }
  refine F.mkContinuous 1 ?_
  intro u
  change ‖(innerSL ℂ u).restrictScalars ℝ‖ ≤ _
  rw [norm_restrictScalars,innerSL_apply_norm,one_mul]

theorem dual_le : ‖dual‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  change ‖(innerSL ℂ u).restrictScalars ℝ‖ ≤ _
  rw [norm_restrictScalars,innerSL_apply_norm,one_mul]

theorem project {u : Plane → State} (hu : ContDiff ℝ ∞ u) {L : Pair →L[ℝ] Plane}
    (hl : ‖L‖ ≤ 1) (n : ℕ) (p : Pair) :
    ‖iteratedFDeriv ℝ n (u ∘ L) p‖ ≤ ‖iteratedFDeriv ℝ n u (L p)‖ := by
  rw [L.iteratedFDeriv_comp_right hu p (show (n:WithTop ℕ∞) ≤ ∞ by
    exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa using (pow_le_one₀ (norm_nonneg _) hl : ‖L‖^n ≤ 1)

def rowFst (u : Plane → State) : Pair → Row := dual ∘ u ∘ fst ℝ Plane Plane
def colSnd (v : Plane → State) : Pair → State := v ∘ snd ℝ Plane Plane

theorem first_bound {u : Plane → State} (hu : ContDiff ℝ ∞ u) (n : ℕ) (p : Pair) :
    ‖iteratedFDeriv ℝ n (rowFst u) p‖ ≤ ‖iteratedFDeriv ℝ n u p.1‖ := by
  have hc := hu.comp (fst ℝ Plane Plane).contDiff
  refine (dual.norm_iteratedFDeriv_comp_left (hc.contDiffAt (x:=p)) (n:=n)
    (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) dual_le).trans
    (project hu (ContinuousLinearMap.norm_fst_le ℝ Plane Plane) n p)

theorem second_bound {v : Plane → State} (hv : ContDiff ℝ ∞ v) (n : ℕ) (p : Pair) :
    ‖iteratedFDeriv ℝ n (colSnd v) p‖ ≤ ‖iteratedFDeriv ℝ n v p.2‖ :=
  project hv (ContinuousLinearMap.norm_snd_le ℝ Plane Plane) n p

#print axioms dual_le
#print axioms project
#print axioms first_bound
#print axioms second_bound
end Helmholtz.P1S4Embed
end
