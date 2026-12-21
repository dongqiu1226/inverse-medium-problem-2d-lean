import ProfileJets
import ScSmoothFamily
import ScMomentumIBP

/-! Converting the signed mollifier estimates on fixed lists to the
multilinear norm. At a fixed order there are only two continuations of
each word. No constant depends on the regularization scale. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc.Directions
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Concentration.Lines (real_tuple_diff)

theorem finite_succ {f : Plane → ℝ} {n : ℕ} :
    ContDiff ℝ (n+1 : ℕ) f ↔ Differentiable ℝ f ∧ ContDiff ℝ n (fderiv ℝ f) := by
  simp [Nat.cast_succ,contDiff_succ_iff_fderiv]

theorem finite_along {f : Plane → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n+1 : ℕ) f) (v : Plane) : ContDiff ℝ n (step f v) :=
  (finite_succ.mp hf).2.clm_apply contDiff_const

theorem along_iterated {f : Plane → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n+1 : ℕ) f) (v : Plane) (x : Plane) (m : Fin n → Plane) :
    iteratedFDeriv ℝ n (step f v) x m =
      iteratedFDeriv ℝ (n+1) f x (Fin.snoc m v) := by
  induction n generalizing x with
  | zero =>
    have hm : (Fin.snoc m v : Fin 1 → Plane) = Fin.cons v m := by
      funext i
      fin_cases i
      change (Fin.snoc m v : Fin 1 → Plane) (Fin.last 0) = _
      rw [Fin.snoc_last]
      rfl
    rw [hm,← (real_tuple_diff hf m x).2 v]
    simp only [iteratedFDeriv_zero_apply,step]
  | succ n ih =>
    have hm : (Fin.cons (m 0) (Fin.tail m) : Fin (n+1) → Plane) = m := by
      funext i
      exact Fin.cases rfl (fun j => by rw [Fin.cons_succ]; rfl) i
    have heq : (Fin.snoc m v : Fin (n+2) → Plane) =
        Fin.cons (m 0) (Fin.snoc (Fin.tail m) v) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change (Fin.snoc m v : Fin (n+2) → Plane) (0 : Fin (n+1)).castSucc = _
        rw [Fin.snoc_castSucc,Fin.cons_zero]
      · rw [Fin.cons_succ]
        refine Fin.lastCases ?_ (fun k => ?_) j
        · change (Fin.snoc m v : Fin (n+2) → Plane) (Fin.last (n+1)) = _
          rw [Fin.snoc_last, Fin.snoc_last]
        · change (Fin.snoc m v : Fin (n+2) → Plane) k.succ.castSucc = _
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          rfl
    have he : (fun z => iteratedFDeriv ℝ n (step f v) z (Fin.tail m)) =
        fun z => iteratedFDeriv ℝ (n+1) f z (Fin.snoc (Fin.tail m) v) :=
      funext fun z => ih
        (hf.of_le (by exact_mod_cast Nat.le_succ (n+1))) z (Fin.tail m)
    calc
      _ = fderiv ℝ (fun z => iteratedFDeriv ℝ n (step f v) z (Fin.tail m)) x (m 0) :=
        (by
          have h := (real_tuple_diff (finite_along hf v) (Fin.tail m) x).2 (m 0)
          rw [hm] at h
          exact h.symm)
      _ = _ := by rw [he,(real_tuple_diff hf _ _).2, ← heq]

variable {f : Plane → ℝ} {x : Plane} {n : ℕ} {A : ℝ}

theorem smooth_order (h : ContDiff ℝ ∞ f) (i : ℕ) : ContDiff ℝ i f :=
  h.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)

theorem lift_along_bound (hf : ContDiff ℝ ∞ f) (hA : 0 ≤ A)
    (h : ∀ v : Plane, ‖iteratedFDeriv ℝ n (step f v) x‖ ≤ A * ‖v‖) :
    ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ A := by
  apply ContinuousMultilinearMap.opNorm_le_bound hA
  intro m
  let v := m (Fin.last n)
  let u : Fin n → Plane := fun i => m i.castSucc
  have he : (Fin.snoc u v : Fin (n+1) → Plane) = m := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
  have hi := (iteratedFDeriv ℝ n (step f v) x).le_opNorm u
  rw [along_iterated (smooth_order hf (n+1)),he] at hi
  apply hi.trans
  apply (mul_le_mul_of_nonneg_right (h v) (by positivity : 0 ≤ ∏ k, ‖u k‖)).trans
  rw [Fin.prod_univ_castSucc (fun j => ‖m j‖)]
  change A*‖v‖*(∏ k, ‖u k‖) ≤ A*((∏ k, ‖u k‖)*‖v‖)
  exact le_of_eq (by ring)


theorem axes (hs : ContDiff ℝ ∞ f) {B : ℝ} (hp : 0 ≤ A) (hq : 0 ≤ B)
    (h₀ : ‖iteratedFDeriv ℝ n (step f (axis 0)) x‖ ≤ A)
    (h₁ : ‖iteratedFDeriv ℝ n (step f (axis 1)) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ A+B := by
  apply lift_along_bound hs (add_nonneg hp hq)
  intro v
  have hv (i : Coord) : ‖component v i‖ ≤ ‖v‖ := by
    simpa only [unit_axis,mul_one,component] using norm_inner_le_norm v (axis i) (𝕜:=ℝ)
  have he : step f v = component v 0 • step f (axis 0) + component v 1 • step f (axis 1) := by
    funext y
    have h := congrArg (fderiv ℝ f y) (sum_components v).symm
    rw [Fin.sum_univ_two,map_add,map_smul,map_smul] at h
    exact h
  have hn (i : Coord) : ContDiffAt ℝ n (step f (axis i)) x :=
    (smooth_order (step_smooth hs _) n).contDiffAt
  erw [he,iteratedFDeriv_add_apply ((hn 0).const_smul (component v 0))
    ((hn 1).const_smul (component v 1)),
    iteratedFDeriv_const_smul_apply' (hn 0),iteratedFDeriv_const_smul_apply' (hn 1)]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,mul_comm (A+B),mul_add]
  exact add_le_add (mul_le_mul (hv 0) h₀ (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (hv 1) h₁ (norm_nonneg _) (norm_nonneg _))

def cost (J : List Plane → ℝ) : ℕ → ℝ
  | 0 => |J []| + 1
  | n+1 => cost (fun w => J (w ++ [axis 0])) n + cost (fun w => J (w ++ [axis 1])) n

theorem cost_pos (J : List Plane → ℝ) (n : ℕ) : 0 < cost J n := by
  induction n generalizing J with
  | zero => simp only [cost]; positivity
  | succ n ih => rw [cost]; exact add_pos (ih _) (ih _)

theorem append_one (f : ScalarField) (w : List Plane) (v : Plane) :
    along f (w ++ [v]) = along (step f v) w := by
  induction w with
  | nil => rfl
  | cons u w ih => simp only [List.cons_append,along,ih]

theorem directional (hs : ContDiff ℝ ∞ f) (J : List Plane → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hw : ∀ w : List Plane, w.length = n → |along f w x| ≤ J w*r) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ cost J n*r := by
  induction n generalizing f J with
  | zero =>
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,cost]
    exact (hw [] rfl).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one)) hr)
  | succ n ih =>
    have hi (v : Plane) : ‖iteratedFDeriv ℝ n (step f v) x‖ ≤
        cost (fun w => J (w ++ [v])) n*r := by
      apply ih (step_smooth hs v)
      intro w h
      rw [← append_one]
      exact hw _ (by simp [h])
    rw [cost,add_mul]
    exact axes hs (mul_nonneg (cost_pos _ _).le hr) (mul_nonneg (cost_pos _ _).le hr)
      (hi _) (hi _)

end Helmholtz.Nontrapping.ShellGain.Arc.Directions
end
