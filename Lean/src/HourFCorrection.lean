import HourFFrequencyPairs

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! An equation with rapid forcing is reduced to the exactly
homogeneous case on a smaller ball. The correction is the actual
outgoing inverse applied to a compactly supported part of the residual.
Only polynomial control of that inverse is needed. -/

variable {r p : ℕ} {h : LensData r p} {F : ℝ → DiskOp}
    {A : Op ℂ LocalOp} {lee : LeeFlow (Phase ℂ)} {B : ℂ → ℂ}
    {N k t : ℕ → ℝ} {u v : ℕ → Waves area} {U : Set ℂ} {z : ℂ}

theorem rapid_field (o : Optics F A lee B) (d : Mesh N k) (h : LensData r p)
    (hu : Negligible (scale k) u) :
    Negligible (scale k) (fieldSeq h F k u) := by
  apply rapid_product d.pos (mod_mul d.pos (mod_const _ (93:ℝ)) (mod_k d)) hu
  intro n
  have hb := (background_eq (medium h) (disk_margin h).1 (disk_margin h).2.1
    (d.pos n) (d.upper n) (o.free _ (d.large n)).2).2
  have hn : ‖R (medium h) (F (k n))‖ ≤ 93*k n := by simpa [scale] using hb
  exact ((R (medium h) (F (k n))).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hn.trans (le_abs_self _)) (norm_nonneg _))

theorem silent_rapid (hu : Negligible t u) (x : ℂ × ℂ) : silent t u x := by
  refine ⟨1,zero_lt_one,?_⟩
  intro φ _ _ _ j
  obtain ⟨C,hC⟩ := hu j
  refine ⟨‖embed area (value φ)‖*C,?_⟩
  filter_upwards [hC] with n hn
  intro ξ _
  rw [mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (probe_norm φ _ _) hn
    (norm_nonneg _) (norm_nonneg _))

theorem quiet_quasimode (o : Optics F A lee B) (d : Mesh N k)
    (hu : Quasimode (medium h) U (scale k) u)
    (ho : IsOpen U) (hc : closure U ⊆ Metric.ball (0:ℂ) 4) (hz : z ∈ U)
    (hw : ∀ ξ, (z,ξ) ∉ WF A (scale k) u) :
    Quiet (scale k) u z := by
  obtain ⟨hm,g,hg,hr,he⟩ := hu
  obtain ⟨s,hs,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  obtain ⟨φ,hφ,hφ',hφs,hφ₁⟩ := bigger_bump (half_pos hs) (half_lt_self hs) z
  have hφU : tsupport φ ⊆ U := hφs.trans
    ((Metric.closedBall_subset_ball (by linarith : (s/2+s)/2 < s)).trans hb)
  let f := fun n => spatial φ (g n)
  let w := fieldSeq h F k f
  let D := Metric.ball z (s/2)
  have hD : D ⊆ U := (Metric.ball_subset_ball (half_le_self hs.le)).trans hb
  have hd : closure D ⊆ Metric.ball (0:ℂ) 4 := (closure_mono hD).trans hc
  have hz' : ‖z‖ < 4 := by simpa [Metric.mem_ball] using hc (subset_closure hz)
  have hw' : Moderate (scale k) w := o.field_bound d h (mod_op d.pos hg _)
  have hf : Negligible (scale k) w := rapid_field o d h (hr φ hφ hφ' hφU)
  have hab : Moderate (scale k) (fun n => u n - w n) := hm.sub hw' d.pos d.upper
  have hs' (n : ℕ) : Weak insertTest (freeDifferential (scale k n))
      (baseOp area coordinates (medium h)) (u n-w n) (g n-f n) := by
    intro a
    rw [inner_sub_right,inner_sub_right,he n a]
    exact congrArg (fun x => inner ℂ (insertTest a) (g n) - x) (o.field_weak d h f n a)
  have hzero (n : ℕ) : ∀ᵐ x ∂area, coordinates x ∈ D → (g n-f n) x = 0 := by
    filter_upwards [Lp.coeFn_sub (g n) (f n),pointwise_ae area (value φ) (g n)] with x hx hv
    intro hz₀
    rw [hx,Pi.sub_apply]
    change g n x - pointwise area (value φ) (g n) x = 0
    rw [hv]
    simp [value,hφ₁ _ (Metric.ball_subset_closedBall hz₀)]
  have hwin : UniformWindow (scale k) (fun n => u n-w n) z freqBall := by
    refine uniform_window d.pos d.anti d.zero o.loc hab hz' (isCompact_closedBall _ _) ?_
    intro ξ _ hx
    rcases wf_sub d.pos d.upper d.anti d.zero o.loc hm hw' hz' hx with h₁|h₂
    · exact hw ξ h₁
    exact (o.loc _ d.pos d.anti d.zero w hw' (z,ξ) hz').mpr (silent_rapid hf _) h₂
  obtain ⟨ρ,hρ,H⟩ := energy_iteration (medium h) (disk_margin h).1 d.pos d.upper
    hab hs' o.interior o.green o.plancherel Metric.isOpen_ball hd
      (Metric.mem_ball_self (half_pos hs)) hzero hwin
  refine ⟨ρ,hρ,?_⟩
  intro ψ hψ hψ' hsψ
  have hv := hf.bounded (R:=fun _ => spatial ψ) (norm_nonneg _) (fun _ => le_rfl)
  simpa only [map_sub,sub_add_cancel] using (H ψ hψ hψ' hsψ).add hv

theorem rapid_quasimode (o : Optics F A lee B) (d : Mesh N k)
    (hu : Quasimode (medium h) U (scale k) u)
    (ho : IsOpen U) (hc : closure U ⊆ Metric.ball (0:ℂ) 4)
    (hw : ∀ y ∈ WF A (scale k) u, y.1 ∉ U) :
    RapidOn U (scale k) u := by
  intro φ _ hφ hs
  have H (z : ℂ) (hz : z ∈ tsupport φ) : Quiet (scale k) u z :=
    quiet_quasimode o d hu ho hc (hs hz) (fun ξ hξ => hw (z,ξ) hξ (hs hz))
  obtain ⟨ψ,hψ,hv⟩ := capture_compact hφ H
  have he (n : ℕ) : spatial φ (spatial ψ (u n)) = spatial φ (u n) := by
    refine spatial_eq (Subset.rfl) ?_
    filter_upwards [pointwise_ae area (value ψ) (u n)] with x hx
    intro hz
    rw [spatial,hx]
    simp [value,hψ _ hz]
  simpa only [he] using hv.bounded (R:=fun _ => spatial φ) (norm_nonneg _) (fun _ => le_rfl)

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
