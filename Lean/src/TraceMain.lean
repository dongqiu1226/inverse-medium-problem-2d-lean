import BoundaryChecks
import NextB3Layout
import CoWKBTrace
import NextA1Flat
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc.Flat
open MeasureTheory Set Metric Filter
open scoped Topology Real ContDiff
open Helmholtz.Paper.SmoothRows Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single Helmholtz.Simple.ContinuousBand

/-- O. R. Pembery, thesis, Theorem 2.57, applied to the disk of radius b.
The witnesses on the larger disk have global L² norms, dominating the
restriction norms. The arclength parametrization has speed one. -/
def MultiplicativeTrace : Prop :=
  ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, b < l →
    ∀ (u : Plane → ℂ) (w : Signal) (v : Fin 2 → Signal),
    Continuous u → agreesOn u w l → (∀ i, weakFirst l w (v i) i) →
    let E := fun s => ‖u (boundaryPoint b s)‖^2
    Integrable E (edgeMeasure (arcLength b)) ∧
    (∫ s, E s ∂edgeMeasure (arcLength b)) ≤ C^2 * ‖w‖ * (‖w‖ + ∑ i, ‖v i‖)

theorem inner_mass {u : Plane → ℂ} {w : Signal} {l D : ℝ}
    (hl : 1 ≤ l) (hw : agreesOn u w l) (hd : ‖w‖ ≤ D) :
    squareBound (volume.restrict (ball (0:Plane) 1)) u D := by
  have he : ‖w‖^2 = ∫ x, ‖w x‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) w w
  have hi : Integrable (fun x => ‖w x‖^2) := (Lp.memLp w).norm.integrable_sq
  have eq : (fun x => ‖w x‖^2) =ᵐ[volume.restrict (ball (0:Plane) 1)] fun x => ‖u x‖^2 := by
    filter_upwards [ae_restrict_of_ae hw,ae_restrict_mem measurableSet_ball] with x hx hy
    rw [Metric.mem_ball,dist_zero_right] at hy
    rw [hx (hy.le.trans hl)]
  refine ⟨hi.restrict.congr eq,?_⟩
  rw [← integral_congr_ae eq]
  exact (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x => sq_nonneg _) hi).trans
    (he.ge.trans (pow_le_pow_left₀ (norm_nonneg _) hd 2))

theorem trace_cost {C P D h X Y : ℝ} (hc : 0 ≤ C) (hp : C ≤ P) (hh : 0 < h)
    (hs : h ≤ 1) (hx : 0 ≤ X) (hy : 0 ≤ Y) (he : X+h*Y ≤ D) :
    C^2 * X * (X+Y) ≤ (P*D/Real.sqrt h)^2 := by
  have hxD : X ≤ D := by nlinarith
  have hxy : h*(X+Y) ≤ D := by nlinarith
  rw [div_pow,Real.sq_sqrt hh.le,le_div_iff₀ hh]
  calc
    _ = C^2 * X * (h*(X+Y)) := by ring
    _ ≤ P^2 * D * D := mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ hc hp 2) hxD hx (sq_nonneg _))
      hxy (by positivity) (mul_nonneg (sq_nonneg _) (hx.trans hxD))
    _ = _ := by ring

set_option maxHeartbeats 1200000
theorem trace_bound {b l A : ℝ} (t : MultiplicativeTrace) (hb : 1 < b) (hl : b < l)
    (ha : 0 ≤ A) (emb : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (f : Plane → ℂ) (P : ℝ),
    Continuous f → scaledH2 l h f P → ∀ x : Plane, ‖x‖ ≤ 1 → h*‖f x‖ ≤ A*P) :
    ∃ P : ℝ, 0 ≤ P ∧ diskInequalities l b P := by
  obtain ⟨C,hc,H⟩ := t b (by linarith)
  refine ⟨max C A,hc.trans (le_max_left _ _),?_⟩
  intro h hh hs u hu D hd hn
  have point := emb h hh hs u D hu hn
  obtain ⟨w,v,G,hw,_,hv,_,hsize⟩ := hn
  have hy : 0 ≤ ∑ i, ‖v i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hG : 0 ≤ ∑ i, ∑ j, ‖G i j‖ :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have he : ‖w‖ + h*(∑ i, ‖v i‖) ≤ D :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg h) hG)) hsize
  obtain ⟨hi,hB⟩ := H l hl u w v hu hw (fun i => (hv i).1)
  exact ⟨⟨hi,hB.trans (trace_cost hc (le_max_left _ _) hh hs (norm_nonneg _) hy he)⟩,
    inner_mass (by linarith : 1 ≤ l) hw ((le_add_of_nonneg_right (mul_nonneg hh.le hy)).trans he),
    fun x hx => (point x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)⟩

theorem disk_facts (p : Helmholtz.Direct.Comparison.PoissonInteriorL2)
    (t : MultiplicativeTrace) : Helmholtz.Simple.Upper.Defect.Cone.DiskFacts := by
  intro b l L hb hl hL
  obtain ⟨A,ha,emb⟩ := inner_embedding (hb.trans hl)
  obtain ⟨P,hp,H⟩ := trace_bound t hb hl ha emb
  obtain ⟨Q,hq,G⟩ := variable_interior p (by linarith : 0 < l) hL
  exact ⟨P,Q,hp,hq,H,G⟩

#print axioms disk_facts
#print axioms trace_bound
end Helmholtz.Nontrapping.ShellGain.Arc.Flat
end
