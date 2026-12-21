import InxAcoustic
import InxClosure

/-!
TeX 139–168, 2035–2061. Apply the outgoing source formula on the
actual smooth signed media. Restriction to the support disk is proved
here. The physical forward map remains the same for every sample,
direction and frequency.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ContDiff

namespace Helmholtz.Direct.Acoustic
open Helmholtz.Direct.Cut Helmholtz.Radial
open Helmholtz.Optimality.AngularParity Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Optimality.AngularParity.Disk.LogTail

theorem smooth_of_geometry {n : Medium} (hn : basicGeometry n) : SmoothMedium n := by
  refine ⟨hn.1,?_,fun z hz ↦ hn.2.1 z (by linarith)⟩
  intro z
  exact lt_of_lt_of_le (by norm_num) (hn.2.2 z).1

theorem disk_mem {u : Plane → ℂ} (hu : Continuous u) : MemLp u 2 μ := by
  have hc : IsCompact domain := isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hu.continuousOn
  refine MemLp.of_bound hu.aestronglyMeasurable C ?_
  filter_upwards [domain_ae] with z hz
  exact hC z hz

theorem disk_formula {H : Profile} (h : SourceFormula H)
    {N : ℕ} {a k α : ℝ} {s : Bool}
    (hs : SmoothMedium (signedMedium N a s)) (hk : 0 < k)
    {u : Plane → ℂ} (hu : OutgoingSolution (signedMedium N a s) k α u)
    {v : Field μ} (hv : ∀ᵐ x ∂μ, v x=u x) (z : Plane) :
    (u-inc k α) z =
      ∫ y, green H k ‖z-y‖ * (multiplier N a s y * v y) ∂μ := by
  let w (y : Plane) := green H k ‖z-y‖ * (multiplier N a s y * u y)
  have hz (y : Plane) (hy : y ∉ domain) : w y=0 := by
    simp [w,multiplier,zero_off_disk N a s hy]
  calc
    _ = ∫ y : Plane, w y := (h _ hs k hk α u hu z).2
    _ = ∫ y, w y ∂μ := (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [hv] with y hy
      rw [hy]

def dataPair (F : Forward) (N : ℕ) (a : ℝ) : FrequencyData :=
  fun k s ↦ F (signedMedium N a s) k

theorem outgoing_is_measured {H : Profile} (h : SourceFormula H)
    {F : Forward} (hF : Realizes F) {N : ℕ} {a k : ℝ}
    (hs : ∀ s, basicGeometry (signedMedium N a s)) (hk : 0 < k) :
    measured H k N a (dataPair F N a k) := by
  classical
  have h₀ (s : Bool) := smooth_of_geometry (hs s)
  choose u hu using fun (s : Bool) (α : ℝ) ↦ hF _ (h₀ s) k hk α
  have hm (s : Bool) (α : ℝ) : MemLp (u s α) 2 μ :=
    disk_mem (hu s α).1.1.1.continuous
  let v (s : Bool) (α : ℝ) := (hm s α).toLp (u s α)
  have hv (s : Bool) (α : ℝ) : ∀ᵐ x ∂μ, v s α x=u s α x := (hm s α).coeFn_toLp
  have he (s : Bool) (α : ℝ) (z : Plane) :
      (u s α-inc k α) z = scattered H k N a v s α z :=
    disk_formula h (h₀ s) hk (hu s α).1 (hv s α) z
  refine ⟨v,?_,?_⟩
  · intro s α
    filter_upwards [hv s α] with x hx
    change v s α x = inc k α x + scattered H k N a v s α x
    rw [hx,← he,Pi.sub_apply]
    abel
  · intro s β α
    have hh : scaledField H k N a v s β α = normalizedScatter k (u s α-inc k α) β := by
      funext ρ
      rw [scaledField,normalizedScatter,he]
    rw [hh]
    exact pattern_limit (hu s α).2 β

theorem physical_window {H : Profile} (h : SourceFormula H)
    {F : Forward} (hF : Realizes F) {N : ℕ} {a k₀ K : ℝ}
    (hs : ∀ s, basicGeometry (signedMedium N a s)) (hk₀ : 0 < k₀) :
    windowData H k₀ K N a (dataPair F N a) := by
  intro k hk
  exact outgoing_is_measured h hF hs (hk₀.trans_le hk.1)

theorem error_eq (F : Forward) (N : ℕ) (a k : ℝ) :
    error F (signedMedium N a false) (signedMedium N a true) k =
      arcError (dataPair F N a k) := rfl

theorem delta_eq (F : Forward) (N : ℕ) (a k₀ K : ℝ) :
    Delta F (signedMedium N a false) (signedMedium N a true) k₀ K =
      maxError k₀ K (dataPair F N a) := rfl

#print axioms smooth_of_geometry
#print axioms disk_mem
#print axioms disk_formula
#print axioms outgoing_is_measured
#print axioms physical_window
#print axioms error_eq
#print axioms delta_eq

end Helmholtz.Direct.Acoustic
end
