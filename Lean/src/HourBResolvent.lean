import HourBAnalysis

/-! main.tex 1961–1965. Subtract the two point-source equations as
distributions on the whole plane. The singular part at the source is
shared. The spatial mass factor is the L² contrast and a uniform bound
on the second interior wave. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Paper.Stationary Helmholtz.Data Helmholtz.Paper.SmoothRows
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Direct.Cut (Resolvent)
open MeasureTheory Filter Set Metric
open scoped Real
set_option maxHeartbeats 1200000

def pointField (s : Survey) (o : Observation) (n : Medium) (k t : ℝ) : Wave :=
  fun x ↦ (Real.sqrt k:ℂ)*o.green n k x (PhaseLift.Single.boundaryPoint s.b t)

def pointMass (s : Survey) (k t : ℝ) (φ : Wave) :=
  ((1/k:ℝ):ℂ)^2 * (Real.sqrt k:ℂ) * φ (PhaseLift.Single.boundaryPoint s.b t)

def Sources (s : Survey) (o : Observation) (S : Set Medium) (k : ℝ) :=
  ∃ G : ℝ → Wave, ∀ n ∈ S, ∀ t : ℝ,
    equation (1/k) n.n (pointField s o n k t) (pointMass s k t) ∧
    radiates (1/k) (pointField s o n k t) ∧
    Continuous (pointField s o n k t - G t)

variable {s : Survey} {o : Observation} {a b : Medium}
  {k C M : ℝ} {S : Set Medium} {R : Resolvent}

theorem physical_source (hb : BoundedProbe (bulk s o b k) M) (a : Medium) (t : ℝ) :
    ∃ f : Helmholtz.Direct.Cut.Space,
      (∀ᵐ x : Plane, f x = errorSource a.n b.n (pointField s o b k t) x) ∧
      ‖f‖ ≤ M*energyError a b := by
  let F := errorSource a.n b.n (pointField s o b k t)
  have he (x : Plane) : F x = -(delta a b x:ℂ)*bulk s o b k x t := by
    by_cases hx : x ∈ ball (0:Plane) 1
    · simp only [F,errorSource,pointField,delta,bulk,if_pos hx,Complex.ofReal_sub]
      ring
    have hu : 1 ≤ ‖x‖ := by simpa [mem_ball] using hx
    simp [F,errorSource,delta,a.exterior x hu,b.exterior x hu]
  have hm : Measurable F := by
    rw [funext he]
    exact (Complex.continuous_ofReal.measurable.comp (delta_meas a b)).neg.mul
      (hb.slice measurable_id measurable_const)
  have hM := (norm_nonneg _).trans (hb.2 0 t)
  obtain ⟨hd,hd'⟩ := delta_energy a b
  have hle (x : Plane) : ‖F x‖^2 ≤ M^2*|delta a b x|^2 := by
    rw [he,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb.2 x t) 2)
      (sq_nonneg _)
  have hi : Integrable (fun x ↦ ‖F x‖^2) := by
    apply (hd.const_mul (M^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hle x
  have hf := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi
  refine ⟨hf.toLp F,hf.coeFn_toLp,?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg hM (norm_nonneg _))
  rw [Columns.energy_repr hf,mul_pow]
  change _ ≤ M^2 * (energyError a b)^2
  rw [← hd',← integral_const_mul]
  exact integral_mono hi (hd.const_mul _) hle

theorem difference_column (hk : 0 < k) (hc : 0 ≤ C)
    (h : Sources s o S k) (ha : a ∈ S) (hb : b ∈ S)
    (hR : cutResolvent R a.n k 1 1) (hr : ‖R‖ ≤ C/k)
    (hm : BoundedProbe (bulk s o b k) M) (t : ℝ) :
    (∫ x, ‖(bulk s o b k-bulk s o a k) x t‖^2 ∂interior 1) ≤
      (C*M*energyError a b/k⁻¹)^2 := by
  obtain ⟨G,hG⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := hG a ha t
  obtain ⟨h₄,h₅,h₆⟩ := hG b hb t
  have hcont : Continuous (pointField s o b k t - pointField s o a k t) := by
    simpa only [sub_sub_sub_cancel_right] using h₆.sub h₃
  have hsup := errorSource_supported (m:=a.n) (n:=b.n) (R:=1)
    (fun x hx ↦ a.exterior x hx.le) (fun x hx ↦ b.exterior x hx.le) (pointField s o b k t)
  obtain ⟨f,hf,hcap⟩ := physical_source hm a t
  have hh := resolvent_representation hk hR hcont hsup hf
    (equation_difference h₁ h₄) (h₅.sub h₂)
  let w := ((k:ℂ)^2) • R f
  have hw : ‖w‖ ≤ C*M*energyError a b/k⁻¹ := by
    unfold w
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    refine (mul_le_mul_of_nonneg_left ((R.le_opNorm f).trans
      (mul_le_mul hr hcap (norm_nonneg _) (by positivity))) (sq_nonneg k)).trans_eq ?_
    field_simp
    <;> ring
  have he : (fun x ↦ ‖(bulk s o b k-bulk s o a k) x t‖^2) =ᵐ[interior 1]
      fun x ↦ ‖w x‖^2 := by
    filter_upwards [ae_restrict_of_ae hh,ae_restrict_mem measurableSet_ball] with x hx hu
    have hx' : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using ball_subset_closedBall hu
    simp only [w,hx hx',Pi.sub_apply,bulk,if_pos hu,pointField]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  rw [integral_congr_ae he]
  refine (setIntegral_le_integral hi (Eventually.of_forall (fun _ ↦ sq_nonneg _))).trans ?_
  rw [← Columns.energy_id]
  exact pow_le_pow_left₀ (norm_nonneg _) hw 2

theorem difference_hs (hk : 0 < k) (hc : 0 ≤ C)
    (h : Sources s o S k) (ha : a ∈ S) (hb : b ∈ S)
    (hR : cutResolvent R a.n k 1 1) (hr : ‖R‖ ≤ C/k)
    (hP : Columns.finite (bulk s o a k)) (hm : BoundedProbe (bulk s o b k) M) :
    Columns.hs (interior 1) (perimeter s) (bulk s o b k-bulk s o a k) ≤
      rowCost s (C*M)*energyError a b/k⁻¹ := by
  letI := observation_disk_finite 1
  letI : IsFiniteMeasure (perimeter s) := observation_edge_finite _
  have hM := (norm_nonneg _).trans (hm.2 0 0)
  have hx : 0 ≤ energyError a b := norm_nonneg _
  have hf : Columns.finite (bulk s o b k) := ⟨M,hm⟩
  unfold rowCost
  apply le_of_sq_le_sq _ (by positivity)
  rw [Columns.hs_sq]
  refine (integral_mono (hf.diff hP).square (integrable_const _)
    (difference_column hk hc h ha hb hR hr hm)).trans_eq ?_
  rw [integral_const,smul_eq_mul]
  simp only [div_pow,mul_pow,Real.sq_sqrt measureReal_nonneg]
  ring

#print axioms difference_hs
end Helmholtz.Simple.Upper
end
