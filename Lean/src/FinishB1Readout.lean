import FinishB1Evaluation

/-! The mixed derivative is a sum of the variation of the coefficient
at fixed position and its spatial derivative at fixed coefficient. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.P1S5Prior
open scoped Topology ContDiff
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1536
attribute [local instance] modelGroup modelSpace jetGroup jetSpace
set_option backward.isDefEq.respectTransparency false

abbrev Mixed := Model × Plane

def read (i : ℕ) (hi : i ≤ 4) (z : Mixed) := sample i hi z.2 z.1

def total (i : ℕ) (hi : i < 4) (z : Mixed) : Mixed →L[ℝ] Der i :=
  (sample i hi.le z.2).comp (ContinuousLinearMap.fst ℝ Model Plane) +
    (link i (read (i+1) hi z)).comp (ContinuousLinearMap.snd ℝ Model Plane)

theorem read_cont (i : ℕ) (hi : i ≤ 4) : Continuous (read i hi) := by
  have h : Continuous (fun z : Mixed => z.1.val (clamp z.2)) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (clamp_cont.comp continuous_snd))
  exact (continuous_apply (⟨i,by omega⟩ : Fin 5)).comp h

theorem read_diff (i : ℕ) (hi : i < 4) (z : Mixed) :
    HasFDerivAt (read i hi.le) (total i hi z) z := by
  have hx := sample_space i hi z.1 z.2
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at hx
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)
  intro ε hε
  have hp := half_pos hε
  filter_upwards [(continuous_snd.tendsto z).eventually (hx hp),ball_mem_nhds z hp]
    with y hy hy'
  have h₁ : ‖y.1-z.1‖ ≤ ‖y-z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ : ‖y.2-z.2‖ ≤ ‖y-z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have h₃ : ‖y-z‖ ≤ ε/2 := by rw [← dist_eq_norm]; exact (mem_ball.mp hy').le
  have h₄ : ‖(sample i hi.le y.2 - sample i hi.le z.2) (y.1-z.1)‖ ≤ ε/2 * ‖y-z‖ :=
    ((sample i hi.le y.2 - sample i hi.le z.2).le_opNorm _).trans
      (mul_le_mul ((sample_lip i hi _ _).trans (h₂.trans h₃)) h₁
        (norm_nonneg _) hp.le)
  have hh : read i hi.le y - read i hi.le z - total i hi z (y-z) =
      (sample i hi.le y.2 - sample i hi.le z.2) (y.1-z.1) +
      (sample i hi.le y.2 z.1 - sample i hi.le z.2 z.1 -
        link i (sample (i+1) hi z.2 z.1) (y.2-z.2)) := by
    change sample i hi.le y.2 y.1 - sample i hi.le z.2 z.1 -
      (sample i hi.le z.2 (y.1-z.1) + link i (sample (i+1) hi z.2 z.1) (y.2-z.2)) = _
    simp only [ContinuousLinearMap.sub_apply,map_sub]
    abel
  rw [hh]
  exact (norm_add_le _ _).trans ((add_le_add h₄
    (hy.trans (mul_le_mul_of_nonneg_left h₂ hp.le))).trans_eq (by ring))

theorem read_smooth (j i : ℕ) (h : i+j ≤ 4) :
    ContDiff ℝ j (read i (by omega)) := by
  induction j generalizing i with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact read_cont _ _
  | succ j ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    refine ⟨total i (by omega),?_,read_diff i (by omega)⟩
    exact (((sample_smooth j i (by omega)).comp contDiff_snd).clm_comp contDiff_const).add
      (((link i).contDiff.comp (ih (i+1) (by omega))).clm_comp contDiff_const)

theorem readout_smooth : ContDiff ℝ 4 (fun z : Mixed => readout z.1 z.2) := by
  have h : ContDiff ℝ 4 (read 0 (by decide)) := by
    simpa using read_smooth 4 0 (by decide)
  exact (continuousMultilinearCurryFin0 ℝ Plane ℝ).contDiff.comp h

theorem readout_one : ContDiff ℝ 3 (fun z : Mixed => fderiv ℝ (readout z.1) z.2) := by
  have h : ContDiff ℝ 3 (read 1 (by decide)) := by
    simpa using read_smooth 3 1 (by decide)
  convert! (continuousMultilinearCurryFin1 ℝ Plane ℝ).contDiff.comp h using 1
  funext p
  ext y
  simp only [Function.comp_apply,read,sample_eq]
  change _ = iteratedFDeriv ℝ 1 (readout p.1) p.2 (fun _ => y)
  rw [iteratedFDeriv_one_apply]

theorem readout_inj {u v : Model} (h : readout u = readout v) : u = v := by
  apply Subtype.ext
  ext1 x
  have hx := congrFun ((readout_spec u).2.symm.trans
    ((congrArg jet h).trans (readout_spec v).2)) x.1
  have he : clamp x.1 = x := Subtype.ext (clamp_inside (mem_closedBall_zero_iff.mp x.2))
  change u.val (clamp x.1) = v.val (clamp x.1) at hx
  rwa [he] at hx

theorem code_line {a b m : Medium} (ha : ContDiff ℝ 4 a.n) (hb : ContDiff ℝ 4 b.n)
    (hm : ContDiff ℝ 4 m.n) {t : ℝ} (he : m.n = fun x => a.n x + t * (b.n x - a.n x)) :
    code m hm = code a ha + t • (code b hb - code a ha) := by
  apply readout_inj
  funext x
  rw [read_code,he]
  change a.n x + t * (b.n x - a.n x) =
    readout (code a ha) x + t * (readout (code b hb) x - readout (code a ha) x)
  rw [read_code,read_code]

#print axioms readout_smooth
#print axioms readout_one
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
