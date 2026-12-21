import HourFPairing
import HourCRealization

/-! The disk weak graph must hold at every index, even when the
semiclassical bound is only used eventually. At a fixed positive
scale change only momentum in the Wigner test, then rescale the
differential expression on the very same disk. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open RigidStrip (smooth_sequence)
variable {s : ℝ} {M : Model ℂ} {A : Op ℂ LocalOp} {q : Slice ℂ}

def dilated (s : ℝ) (q : Slice ℂ) : Slice ℂ := fun x => q (x.1,s • x.2)

theorem dilated_smooth (s : ℝ) (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (dilated s q) :=
  hq.comp (contDiff_fst.prodMk ((contDiff_const (c:=s)).smul contDiff_snd))

theorem dilated_compact (hs : 0 < s) (hq : HasCompactSupport q) :
    HasCompactSupport (dilated s q) := by
  let f := fun x : ℂ × ℂ => (x.1,s⁻¹ • x.2)
  apply HasCompactSupport.of_support_subset_isCompact (hq.isCompact.image
    (show Continuous f by unfold f; fun_prop))
  intro x hx
  exact ⟨_,subset_tsupport q (show q (x.1,s • x.2) ≠ 0 from hx),
    Prod.ext rfl (inv_smul_smul₀ hs.ne' x.2)⟩

theorem wigner_dilated (f g : CompactTest) (hs : 0 < s) (z ξ : ℂ) :
    wigner f g z s (s • ξ) = wigner f g z 1 ξ := by
  have he (y : ℂ) : plane s y (s • ξ) = plane 1 y ξ := by
    have h : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    unfold plane osc
    dsimp only
    rw [real_inner_smul_right]
    congr 1
    push_cast
    field_simp <;> ring
  simp only [wigner,oscillatory,he]

theorem integral_dilated (f g : CompactTest) (hs : 0 < s) (q : Slice ℂ) (z : ℂ) :
    (∫ ξ, (dilated s q (z,ξ):ℂ) * wigner f g z 1 ξ) =
      (s^2)⁻¹ • ∫ ξ, (q (z,ξ):ℂ) * wigner f g z s ξ := by
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => (q (z,ξ):ℂ) * wigner f g z s ξ) s (hR:=hs.le)
  simpa only [dilated,wigner_dilated f g hs,Complex.finrank_real_complex] using h

theorem op_dilated (w : UncutPairing A) (hs : 0 < s)
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    realOp A s q = realOp A 1 (dilated s q) := by
  apply ContinuousLinearMap.ext
  refine congrFun (test_dense.equalizer (realOp A s q).continuous
    (realOp A 1 (dilated s q)).continuous ?_)
  funext g
  apply test_eq test_dense
  intro f
  simp only [Function.comp_apply]
  rw [w s hs _ (smooth_sequence hq hc),w 1 zero_lt_one _
    (smooth_sequence (dilated_smooth _ hq) (dilated_compact hs hc))]
  simp_rw [integral_dilated f g hs q]
  rw [integral_smul,mul_one,smul_smul,mul_pow (2*π) s,mul_inv]

theorem free_dilated (s : ℝ) (f : CompactTest) :
    freeDifferential s f =
      ((s^2:ℝ):ℂ) • freeDifferential 1 f + (((s^2:ℝ):ℂ)-1) • insertTest f := by
  unfold freeDifferential insertTest
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext1 x
  simp only [kineticDisk,kinetic,ContinuousMap.coe_mk,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,ContinuousMap.comp_apply,smul_eq_mul,
    Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_one,one_pow]
  ring

theorem graph_dilated {u g : Waves area} (s : ℝ) (h : Graph M 1 u g) :
    Graph M s u (((s^2:ℝ):ℂ) • g +
      (((s^2:ℝ):ℂ)-1) • (u + baseOp area coordinates M u)) := by
  intro f
  have hh := h f
  rw [differential,inner_sub_left,← adjoint_inner_right,self_base] at hh
  rw [differential,inner_sub_left,free_dilated,inner_add_left,
    inner_smul_left,inner_smul_left,← adjoint_inner_right,self_base,
    inner_add_right,inner_smul_right,inner_smul_right,inner_add_right,← hh]
  simp only [map_sub,map_one,Complex.conj_ofReal]
  ring

theorem graph_everywhere (w : UncutPairing A) (reg : CutRegular A)
    (bg : M.Background) (hs : 0 < s) (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (u : Waves area) : ∃ g, Graph M s (realOp A s q u) g := by
  rw [op_dilated w hs hq hc]
  obtain ⟨_,_,H⟩ := reg M bg _ (dilated_smooth s hq) (dilated_compact hs hc)
  obtain ⟨g,hg,_⟩ := H 1 zero_lt_one le_rfl u
  exact ⟨_,graph_dilated s hg⟩

#print axioms graph_everywhere
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
