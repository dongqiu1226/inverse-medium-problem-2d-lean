import FinishB4Prior
import HourDSimple

/-! The space of all positive C² Euclidean-exterior coefficients,
with a common lower bound. No escape, simplicity, higher regularity
or uniform upper bounds enter its definition. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing.Disk
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior (Der medium_eq)
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512

abbrev TwoJet := (i : Fin 3) → Der i.val

def record (n : Medium) (x : Plane) : TwoJet := fun i => iteratedFDeriv ℝ i.val n.n x

abbrev Base (c : ℝ) := {u : C(Plane,TwoJet) // ∃ n : Medium, ContDiff ℝ 2 n.n ∧
  (∀ x, c ≤ n.n x) ∧ record n = (u : Plane → TwoJet)}

variable {c : ℝ} {a : Base c} {n : Medium}

def read (a : Base c) : Medium := Classical.choose a.property

theorem info (a : Base c) :
    ContDiff ℝ 2 (read a).n ∧ (∀ x, c ≤ (read a).n x) ∧
      record (read a) = (a.val : Plane → TwoJet) :=
  Classical.choose_spec a.property

def insertMetric (n : Medium) (hd : ContDiff ℝ 2 n.n) (hc : ∀ x, c ≤ n.n x) : Base c :=
  ⟨⟨record n,continuous_pi fun i =>
    hd.continuous_iteratedFDeriv (by exact_mod_cast (show i.val ≤ 2 by omega))⟩,
    n,hd,hc,rfl⟩

theorem read_insert (n : Medium) (hd : ContDiff ℝ 2 n.n) (hc : ∀ x, c ≤ n.n x) :
    read (insertMetric n hd hc) = n := by
  apply medium_eq
  funext x
  have he := congrFun (congrFun (info (insertMetric n hd hc)).2.2 x) (0 : Fin 3)
  change iteratedFDeriv ℝ 0 (read (insertMetric n hd hc)).n x = iteratedFDeriv ℝ 0 n.n x at he
  rw [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp,Function.comp_apply,
    Function.comp_apply] at he
  exact (continuousMultilinearCurryFin0 ℝ Plane ℝ).symm.injective he

theorem base_limit {u : ℕ → Medium} (hd : ∀ i, ContDiff ℝ 2 (u i).n)
    (hc : ∀ i x, c ≤ (u i).n x) (h₀ : ContDiff ℝ 2 n.n) (hn : ∀ x, c ≤ n.n x)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, Close 2 ε (u i).n n.n) :
    Tendsto (fun i => insertMetric (u i) (hd i) (hc i)) atTop (𝓝 (insertMetric n h₀ hn)) := by
  apply tendsto_subtype_rng.mpr
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K _
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht (ε/2) (half_pos hε)] with i hi
  intro x _
  rw [dist_comm,dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr
    (fun j => (hi j.val (by omega) x).le)

theorem value_cont (c : ℝ) :
    Continuous (fun p : Base c × Plane => (read p.1).n p.2) := by
  have he : Continuous (fun p : Base c × Plane => p.1.val p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have h := (continuousMultilinearCurryFin0 ℝ Plane ℝ).continuous.comp
    ((continuous_apply (0 : Fin 3)).comp he)
  convert! h using 1
  funext p
  simp only [Function.comp_apply]
  rw [← (info p.1).2.2] <;> rfl

theorem first_cont (c : ℝ) :
    Continuous (fun p : Base c × Plane => fderiv ℝ (read p.1).n p.2) := by
  have he : Continuous (fun p : Base c × Plane => p.1.val p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have h := (continuousMultilinearCurryFin1 ℝ Plane ℝ).continuous.comp
    ((continuous_apply (1 : Fin 3)).comp he)
  convert! h using 1
  funext p
  change fderiv ℝ (read p.1).n p.2 =
    continuousMultilinearCurryFin1 ℝ Plane ℝ (p.1.val p.2 1)
  rw [← (info p.1).2.2]
  ext1 y
  change _ = iteratedFDeriv ℝ 1 (read p.1).n p.2 (fun _ => y)
  rw [iteratedFDeriv_one_apply]

theorem second_cont (c : ℝ) :
    Continuous (fun p : Base c × Plane => fderiv ℝ (fderiv ℝ (read p.1).n) p.2) := by
  have he : Continuous (fun p : Base c × Plane => p.1.val p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have h := (continuousMultilinearCurryFin1 ℝ Plane (Plane →L[ℝ] ℝ)).continuous.comp
    ((continuousMultilinearCurryRightEquiv' ℝ 1 Plane ℝ).continuous.comp
      ((continuous_apply (2 : Fin 3)).comp he))
  convert! h using 1
  funext p
  simp only [Function.comp_apply]
  rw [← (info p.1).2.2]
  change _ = continuousMultilinearCurryFin1 ℝ Plane (Plane →L[ℝ] ℝ)
    (continuousMultilinearCurryRightEquiv' ℝ 1 Plane ℝ
      (iteratedFDeriv ℝ (1+1) (read p.1).n p.2))
  rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  ext1 y
  change _ = iteratedFDeriv ℝ 1 (fderiv ℝ (read p.1).n) p.2 (fun _ => y)
  rw [iteratedFDeriv_one_apply]

end Helmholtz.Simple.Diff.Smoothing.Disk
end
