import UnifiedScattering
import FinishCrossSphere

/-! Class C. main.tex 2256–2304, 2489–2517.
The very same free inverse realizes the two estimates of §6 and the
physical scattering matrix. The medium is chosen before the frequency. -/
noncomputable section
namespace Helmholtz.Instability.P1HS.Cone.Manuscript
open MeasureTheory Set
open scoped ContDiff Real
open P1Flow P1Flow.Model P1Flow.Cutoff TestSpace Strip
open Helmholtz.Data Helmholtz.Main Helmholtz.Main.Angular
open Helmholtz.Nontrapping (chart)
open Helmholtz.Interfaces.RayForms (package_medium)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 2800000

variable {F : Forward} {K : KernelFamily} {M : Model ℂ} {N u : ℝ}

theorem material_of_profile (hv : GPSProfile (M.profileV N u)) :
    ∃! m : Material, OnProfile M N u m.val := by
  let g := fun x : Plane => 1 + M.profileV N u (chart x)
  have hd : ContDiff ℝ 1 g :=
    contDiff_const.add ((hv.smooth.of_le (by norm_num)).comp
      chart.toContinuousLinearEquiv.contDiff)
  have hp (x : Plane) : 0 < g x :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (hv.range (chart x)).1
  have he (x : Plane) (hx : 1 ≤ ‖x‖) : g x = 1 := by
    have hx' : 1/2 < ‖chart x‖ := by rw [chart.norm_map]; linarith
    exact (congrArg (fun v : ℝ => 1 + v) (hv.outside _ hx')).trans (add_zero _)
  obtain ⟨m,hm⟩ := package_medium hd.continuous hp he
  have hreg : ContDiff ℝ 1 m.n := by rw [hm]; exact hd
  refine ⟨⟨m,hreg⟩,fun x => congrFun hm x,?_⟩
  intro n hn
  apply Subtype.ext
  exact same_coefficient.mp ((funext hn).trans hm.symm)

theorem matrix_of_profile (p : Paper F) (h : Reads F K)
    (J : ℝ → DiskOp) (k : ℝ) (hk : 1 ≤ k)
    (hd : GPSDirect k⁻¹ (J k)) (law : FreeSourceLaw k (J k))
    (hv : GPSProfile (M.profileV N u)) {m : Material} (hm : OnProfile M N u m.val) :
    scatteringMatrix K m ⟨k,zero_lt_one.trans_le hk⟩ = commonScatter M J N k u := by
  let t : Frequency := ⟨k,zero_lt_one.trans_le hk⟩
  have hd' := forward_readout M N k (J k) u hk hd hv law hm p.physical m.property
  have he := h.operator_eq m t (A:=measuredKernel M N k (J k) u)
    (readout_kernel M N k (J k) hd')
  obtain ⟨w,hw,⟨e⟩⟩ := arc_basis
  letI : Countable w := hw
  have hs : far (measuredKernel M N k (J k) u) = alpha k •
      (commonScatter M J N k u - 1) := by
    rw [← far_lift e,measuredHS_eq e M N k (J k) (zero_lt_one.trans_le hk) u,
      include_smul,matrixHS_eq,commonScatter]
  change 1 + (alpha k)⁻¹ • far (K m t) = _
  have ha : alpha k ≠ 0 := alpha_nonzero t
  rw [he,hs,inv_smul_smul₀ ha,add_comm,sub_add_cancel]

/-- N₀ precedes all amplitudes and all real frequencies. -/
def Linked (K : KernelFamily) (J : ℝ → DiskOp) (M : Model ℂ) :=
  ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ u : ℝ, |u| ≤ (3/2)*(N^3)⁻¹ →
    ∃! m : Material, OnProfile M N u m.val ∧
      ∀ k : ℝ, ∀ hk : 1 ≤ k,
        scatteringMatrix K m ⟨k,zero_lt_one.trans_le hk⟩ = commonScatter M J N k u

def LensResults (K : KernelFamily) :=
  ∃ J : ℝ → DiskOp, (∀ r d : ℕ, 0 < d → Nonempty (LensData r d)) ∧
    ∀ (r p : ℕ) (h : LensData r p),
    let M := diskModel h.model
    OddWindow M J r ∧ GeneratorRange M J ∧ Linked K J M

theorem link_lenses (p : Paper F) (h : Reads F K) (J : ℝ → DiskOp)
    (law : ∀ k : ℝ, 1 ≤ k → GPSDirect k⁻¹ (J k) ∧ FreeSourceLaw k (J k))
    (est : ∀ (r d : ℕ) (a : LensData r d),
      OddWindow (diskModel a.model) J r ∧ GeneratorRange (diskModel a.model) J) :
    LensResults K := by
  refine ⟨J,?_,?_⟩
  · intro r d hd
    obtain ⟨_,hw⟩ := Strip.lens_data r (by norm_num : (0:ℝ) < 1/100)
    obtain ⟨a,_⟩ := hw d hd
    exact ⟨a⟩
  intro r d a
  obtain ⟨bg,hb,_⟩ := WFC1.disk_margin a
  obtain ⟨N₀,hN₀,hv⟩ := (diskModel a.model).profile_margin bg hb
  refine ⟨(est r d a).1,(est r d a).2,N₀,hN₀,?_⟩
  intro N hn u hu
  have hv' := hv N hn u hu
  obtain ⟨m,hm,unique⟩ := material_of_profile hv'
  refine ⟨m,⟨hm,?_⟩,fun n h' => unique n h'.1⟩
  exact fun k hk => matrix_of_profile p h J k hk (law k hk).1 (law k hk).2 hv' hm

#print axioms material_of_profile
#print axioms matrix_of_profile
#print axioms link_lenses
end Helmholtz.Instability.P1HS.Cone.Manuscript
end
