import HourDResponse
import HourAAuxiliary
import ScDefectMultipliers

/-!
The two filter choices in §4.7 can be made once for the whole prior.
In particular both sides of the interaction use the very same test z.
The defect multipliers, frequency supports and L² representatives are
obtained together to prevent choices of unrelated representatives.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial
open Helmholtz.Paper.SmoothRows
open Helmholtz.Nontrapping.ShellGain (physical_inverse physical_dilation)

structure FilterChoice (ε : ℝ) where
  β : Plane → ℝ
  θ : Plane → ℝ
  b : Plane → ℝ
  B : ℝ → Op
  P : Op
  pos : 0 < ε
  flat : flatCut β ε
  cut : plateau θ (3/2) 2
  response : EvenResponse β b
  action : Acts physicalFrame B (fun ξ => (β ξ:ℂ))
  norm : ∀ h, ‖B h‖ ≤ 1
  space : spatial θ P
  bound : ‖P‖ ≤ 1

variable {ε h C D S L : ℝ} {f : Signal} {n : Plane → ℝ}

theorem nonempty_filter (he : 0 < ε) : Nonempty (FilterChoice ε) := by
  obtain ⟨β,θ,B,P,hβ,hθ,hB,hn,hP,hp⟩ := choose_filter he
  obtain ⟨b,hb⟩ := response_kernel actual_response he hβ
  exact ⟨⟨β,θ,b,B,P,he,hβ,hθ,hb,hB,hn,hP,hp⟩⟩

namespace FilterChoice

variable (u : FilterChoice ε)

def test (h : ℝ) (f : Signal) := u.P (u.B h f)

def defect (μ : Measure Plane) (h : ℝ) (n : Plane → ℝ) :=
  multiplyLow u.θ u.b (smoothDefect μ (radius h) n) h

def cost (D : ℝ) := D + defectCost u.b D

theorem project_test (hh : 0 < h) (hf : onDisk (3/2) f) (hQ : quarterPrior f S)
    (hs : ‖f‖ ≤ S) (hc : 1 ≤ C) (hC : ε^(-1/4:ℝ) ≤ C) :
    ‖f-u.test h f‖ ≤ C*h^(1/4:ℝ)*S ∧ ‖u.test h f‖ ≤ C*S ∧
    onDisk 2 (u.test h f) ∧ ∀ᵐ x : Plane,
      u.test h f x = (u.θ x:ℂ)*inverseIntegral (filterSpectrum u.β h f) x := by
  have ht : ∀ᵐ x : Plane, f x ≠ 0 → u.θ x = 1 := by
    filter_upwards [hf] with x hx hn
    exact u.cut.2.2.2.1 x (le_of_not_gt (fun h => hn (hx h)))
  have hp := split_quarter hh u.pos u.flat u.action (u.norm h) u.space u.bound ht hQ
  have hS := (norm_nonneg _).trans hs
  refine ⟨hp.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
    (by positivity)) hS),hp.2.trans (hs.trans (le_mul_of_one_le_left hS hc)),?_,?_⟩
  · filter_upwards [u.space (u.B h f)] with x hx hx'
    simp [test,hx,u.cut.2.2.2.2 x hx'.le]
  · have hfreq : (fun ξ => physicalFrame (u.B h f) ξ) =ᵐ[volume] filterSpectrum u.β h f :=
      u.action h hh f
    have hrep := physical_inverse (u.B h f) ((spectrum_l1 u.flat hh f).congr hfreq.symm)
    filter_upwards [u.space (u.B h f),hrep] with x hx hy
    rw [test,hx,hy]
    congr 1
    apply integral_congr_ae
    filter_upwards [hfreq] with ξ hξ
    rw [hξ]

theorem project_defect {μ : Measure Plane} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hh : 0 < h) (hu : h ≤ 1) (hr : radius h ≤ 1/2)
    (hn : Coefficient n D) (he : ∀ x, 1 < ‖x‖ → n x = 1)
    (hm : Continuous (smoothAt μ n h)) (hc : u.cost D ≤ C) :
    DefectCuts n (smoothAt μ n h) (u.defect μ h n) h C ∧
    Continuous (u.defect μ h n) ∧ (∀ x, 2 ≤ ‖x‖ → u.defect μ h n x = 0) ∧
    ∃ v : Signal, (∀ᵐ x : Plane, v x = ((smoothAt μ n h x - n x:ℝ):ℂ)) ∧
      ∀ x, (u.defect μ h n x:ℂ) =
        (u.θ x:ℂ)*inverseIntegral (filterSpectrum u.β h v) x := by
  obtain ⟨Q,Q₀,v,hQ,hQ₀,hq,hq₀,hhigh,hv,hform⟩ := defect_multipliers
    physical_inverse physical_dilation u.response u.flat u.cut hh hu hr hn he hμ
    (q := smoothDefect μ (radius h) n) rfl (hm.sub hn.diff.continuous)
  have hd := hn.cp.le
  have hc' : 0 ≤ defectCost u.b D :=
    mul_nonneg (mul_nonneg (by norm_num) hd) (mass_nonnegative _)
  have h₁ : D ≤ C := (le_add_of_nonneg_right hc').trans hc
  have h₂ : defectCost u.b D ≤ C := (le_add_of_nonneg_left hd).trans hc
  refine ⟨⟨Q,Q₀,hQ,hQ₀,hq.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)),
    hq₀.trans (mul_le_mul_of_nonneg_right hc (by positivity)),
    hhigh.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))⟩,?_,?_,v,hv,hform⟩
  · have hcont := (Complex.continuous_ofReal.comp u.cut.1.continuous).mul
      (inverse_integrable_continuous (spectrum_l1 u.flat hh v))
    exact (Complex.continuous_re.comp hcont).congr (fun x =>
      by simp only [Function.comp_apply,Pi.mul_apply,← hform,Complex.ofReal_re]; rfl)
  · intro x hx
    simp [defect,multiplyLow,u.cut.2.2.2.2 x hx]

end FilterChoice
#print axioms nonempty_filter
#print axioms FilterChoice.project_test
#print axioms FilterChoice.project_defect
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
