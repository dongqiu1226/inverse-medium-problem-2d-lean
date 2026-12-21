import RealBranch
import Helmholtz.UniformGraf

/-! main.tex 515–530, 637–659. Only scalar cylinder-function facts
are inputs. The constants for the annulus, their independence of K,
and the transfer to the medium-dependent pencil are derived below. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
open Helmholtz.Bessel
namespace Helmholtz.Continuation

/-- The first-kind Hankel family at positive real argument. DLMF 10.2,
10.6.1, 10.17.5, and the order-zero case of 10.23.7 (Graf, paired
integer orders). Values at nonpositive arguments are unrestricted. -/
structure CylinderFacts (H : ℝ → ℕ → ℂ) : Prop where
  regular : ∀ j, ContinuousOn (fun x => H x j) (Ioi 0)
  decay : ∀ j, Tendsto (fun x => H x j) atTop (𝓝 0)
  recurrence : ∀ t : ℝ, 0 < t → ∀ m : ℕ,
    H t (m+2) = ((2 * (m+1 : ℝ) / t : ℝ) : ℂ) * H t (m+1) - H t m
  addition : ∀ u v : ℝ, 0 ≤ u → u < v → ∀ θ : ℝ,
    HasSum (fun j : ℕ => angularPair j θ * (J j u * H v j))
      (H ‖(v:ℂ) - u * Complex.exp (-(Complex.I * θ))‖ 0)

namespace CylinderFacts
variable {H : ℝ → ℕ → ℂ}

theorem tail_constant (h : CylinderFacts H) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ t, ‖H x j‖ ≤ C := by
  obtain ⟨b,hb⟩ := eventually_atTop.1
    ((h.decay j).norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp)))
  have hc : ContinuousOn (fun x => ‖H x j‖) (Icc t b) :=
    (h.regular j).norm.mono fun _ hx => ht.trans_le hx.1
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max 1 M, zero_le_one.trans (le_max_left _ _), ?_⟩
  intro x hx
  rcases le_total b x with hbx|hxb
  · exact (hb x hbx).le.trans (le_max_left _ _)
  · exact (hM (mem_image_of_mem _ (show x ∈ Icc t b from ⟨hx,hxb⟩))).trans
      (le_max_right _ _)

theorem polar (h : CylinderFacts H) {k : ℝ} (hk : 0 < k) :
    PolarGraf H k := by
  intro r s hr hu hs θ
  have hrs : k*r < k*s := mul_lt_mul_of_pos_left (by linarith) hk
  have eq : ‖((k*s:ℝ):ℂ) - ((k*r:ℝ):ℂ) * Complex.exp (-(Complex.I * θ))‖ =
      k * ‖(s:ℂ) - r * Complex.exp (-(Complex.I * θ))‖ := by
    rw [Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc,← mul_sub,norm_mul,
      Complex.norm_of_nonneg hk.le]
  rw [← eq]
  exact h.addition (k*r) (k*s) (mul_nonneg hk.le hr) hrs θ

theorem annular (h : CylinderFacts H) {μ : Measure ℂ}
    (ann : ∀ᵐ y ∂μ, 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ t, HankelData H k C ∧ PolarGraf H k ∧
      ∀ j, AEStronglyMeasurable (fun y : ℂ => H (k*‖y‖) j) μ := by
  obtain ⟨A,ha,hA⟩ := h.tail_constant 0 (by positivity : 0 < t*4)
  obtain ⟨B,_,hB⟩ := h.tail_constant 1 (by positivity : 0 < t*4)
  refine ⟨max A B,ha.trans (le_max_left _ _),?_⟩
  intro k hk
  have hp := ht.trans_le hk
  have lower (y : ℝ) (hy : 4 ≤ y) : t*4 ≤ k*y :=
    mul_le_mul hk hy (by norm_num) hp.le
  refine ⟨⟨fun y hy _ => (hA _ (lower y hy)).trans (le_max_left _ _),
    fun y hy _ => (hB _ (lower y hy)).trans (le_max_right _ _),
    fun y hy _ => h.recurrence _ (lt_of_lt_of_le (by positivity : 0 < t*4) (lower y hy))⟩,
    h.polar hp,?_⟩
  intro j
  have hc : Continuous (fun y : ℂ => H (max (t*4) (k*‖y‖)) j) := by
    apply (h.regular j).comp_continuous
      (show Continuous (fun y : ℂ => max (t*4) (k*‖y‖)) by fun_prop)
    exact fun y => lt_of_lt_of_le (by positivity : 0 < t*4) (le_max_left _ _)
  refine hc.aestronglyMeasurable.congr ?_
  filter_upwards [ann] with y hy
  rw [max_eq_right (lower _ hy.1)]
end CylinderFacts
end Helmholtz.Continuation
end

noncomputable section
open Set MeasureTheory
open scoped Real
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Acoustic
open Helmholtz.ScatteringPhysical Helmholtz.Continuation.GrafDensity
namespace Helmholtz.Continuation.Original.Sobolev

local instance cylinderAngle : Fact (0 < 2 * π) := ⟨by positivity⟩
local notation "Pt" => Helmholtz.Data.Plane
variable {D Y X Z Q R : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
  {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {datum : ℂ → ℂ → ℂ} {A T : ℝ}

theorem physical_from_cylinders {S : Set Medium} {F : Forward} {k₀ : ℝ}
    (hk : 0 < k₀) (fc : ∀ a ∈ S, ContinuousOn (F a) (Ioi 0))
    (G : ℝ → Pt → Pt → ℂ)
    (sym : ∀ k : ℝ, 0 < k → ∀ x y, G k x y = G k y x)
    (hg : ∀ k : ℝ, 0 < k → Integrable (Function.uncurry (G k))
      (Helmholtz.ScatteringPhysical.diskMeasure.prod Helmholtz.ScatteringPhysical.diskMeasure))
    (ann : ∀ᵐ y ∂μ, 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5) (disk : ∀ᵐ x ∂ν, ‖x‖ ≤ 9/8)
    (H : ℝ → ℕ → ℂ)
    (cylinder : CylinderFacts H)
    (data : ∀ t : ℝ, 0 < t → ∃ A T B L : ℝ, 0 ≤ A ∧ 0 ≤ T ∧ 0 ≤ B ∧ 0 ≤ L ∧
      ∀ a ∈ S, ∀ datum : ℂ → ℂ → ℂ, datum = H₁ ∨ datum = H₂ →
        ∃ (m : WaveModel D Y X Z Coeff Q R realise datum A T) (M : ℝ → Angle → Coeff),
          ∀ k ≥ t, ResolventAt μ ν m (M k) H k B L ∧ MemLp (M k) 2 σ ∧
            ∃ v : ℝ → Pt → ℂ, VolumeSolution k a v (G k) ∧ represents k v (F a k) ∧
              ∀ θ, SameDisk (realise (onAngles (M k) θ)) (fun x => field k v θ (chart.symm x))) :
    PhysicalBranches S F k₀ := by
  exact physical_from_resolvent hk fc G sym hg ann disk H (cylinder.annular ann) data


attribute [local instance] Helmholtz.Continuation.GrafDensity.finiteRing
  Helmholtz.Continuation.GrafDensity.finiteDisk

def freeCylinder (H : ℝ → ℕ → ℂ) (k : ℝ) (x y : Pt) : ℂ :=
  outgoingFactor * H (k*‖x-y‖) 0

theorem freeCylinder_symm (H : ℝ → ℕ → ℂ) (k : ℝ) (x y : Pt) :
    freeCylinder H k x y = freeCylinder H k y x := by
  unfold freeCylinder
  rw [norm_sub_rev x y]

/- The physical volume identity uses k² times this symmetric kernel.
See DiskKernelBridge.physical_volume_data for the normalized instance. -/
end Helmholtz.Continuation.Original.Sobolev
end
