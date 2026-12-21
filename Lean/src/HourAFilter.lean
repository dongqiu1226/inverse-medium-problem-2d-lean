import HourAProjected
import HourDFilters

/-!
Choose the shape of both cutoffs before solving the geometric
separation problem. Once the radius is known only their scale changes.
The physical calculation uses angular frequencies and the three-leg
calculation uses cycles. Their bandwidths differ by exactly 2π.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open MeasureTheory Set Filter Metric FourierTransform
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (inverseIntegral posPhase scaled scaled_exists physicalFrame)
open Helmholtz.P1Low (low)
open Helmholtz.P1S4Budget (first divided)
open scoped Real ComplexConjugate SchwartzMap ContDiff

structure Shape where
  b : Plane → ℝ
  t : Plane → ℝ
  flat : plateau b 1 2
  cut : plateau t (3/2) 2

theorem shape_exists : Nonempty Shape := by
  obtain ⟨b,hb⟩ := plateau_exists zero_lt_one (by norm_num : (1:ℝ) < 2)
  obtain ⟨t,ht⟩ := plateau_exists (by norm_num : (0:ℝ) < 3/2) (by norm_num : (3/2:ℝ) < 2)
  exact ⟨⟨b,t,hb,ht⟩⟩

namespace Shape
variable (u : Shape) {ε h C : ℝ} {f : Signal} {p : Plane → ℝ}

def β : 𝓢(Plane,ℂ) :=
  ((plateau_compact u.flat).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp u.flat.1)

def θ : 𝓢(Plane,ℂ) :=
  ((plateau_compact u.cut).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp u.cut.1)

theorem θcompact : HasCompactSupport (u.θ : Plane → ℂ) :=
  (plateau_compact u.cut).comp_left Complex.ofReal_zero

theorem βzero (y : Plane) (hy : 2 < ‖y‖) : u.β y = 0 := by
  change (u.b y:ℂ) = 0
  rw [u.flat.2.2.2.2 y hy.le,Complex.ofReal_zero]

def resize (δ : ℝ) (ξ : Plane) := u.b (δ⁻¹ • ξ)

theorem resize_flat {δ : ℝ} (hd : 0 < δ) : flatCut (u.resize δ) δ := by
  have hn (x : Plane) : ‖δ⁻¹ • x‖ = ‖x‖/δ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),div_eq_inv_mul]
  refine ⟨u.flat.1.comp ((contDiff_const (c := δ⁻¹)).smul (show ContDiff ℝ ∞ (id : Plane → Plane) from contDiff_id)),fun _ => u.flat.2.1 _,?_,?_,?_⟩
  · intro x
    rw [resize,resize,smul_neg,u.flat.2.2.1]
  · intro x hx
    exact u.flat.2.2.2.1 _ (by rw [hn]; exact (div_le_one hd).mpr hx)
  · intro x hx
    exact u.flat.2.2.2.2 _ (by rw [hn]; exact (le_div_iff₀ hd).mpr hx)

def Compatible (δ : ℝ) (F : FilterChoice δ) := F.β = u.resize δ ∧ F.θ = u.t

theorem choose {δ : ℝ} (hd : 0 < δ) : ∃ F : FilterChoice δ, u.Compatible δ F := by
  have hb := u.resize_flat hd
  obtain ⟨b,hb'⟩ := response_kernel actual_response hd hb
  obtain ⟨B,hB,hBn⟩ := scaled_exists physicalFrame
    (Complex.continuous_ofReal.comp hb.1.continuous).measurable zero_le_one
    (fun x => by
      rw [Function.comp_apply,Complex.norm_of_nonneg (hb.2.1 x).1]
      exact (hb.2.1 x).2)
  obtain ⟨P,hP,hPs⟩ := spatial_map u.cut.1.continuous.measurable zero_le_one
    (fun x => (abs_of_nonneg (u.cut.2.1 x).1).le.trans (u.cut.2.1 x).2)
  exact ⟨⟨_,_,b,B,P,hd,hb,u.cut,hb',hB,hBn,hPs,hP⟩,rfl,rfl⟩

variable {F : FilterChoice (turn*ε)}

theorem spectrum (he : 0 < ε) (hF : u.Compatible (turn*ε) F) (h : ℝ) (v : Signal) :
    filterSpectrum F.β h v = low u.β h ε v := by
  funext ξ
  have hx : (turn*ε)⁻¹ • scaled h ξ = (h/ε) • ξ := by
    change (turn*ε)⁻¹ • ((turn*h) • ξ) = _
    rw [smul_smul,show (turn*ε)⁻¹*(turn*h) = h/ε by
      have := turn_pos
      field_simp <;> ring]
  rw [filterSpectrum,hF.1,resize,hx]
  rfl

def localized (ε h : ℝ) (v : Signal) (x : Plane) :=
  u.θ x * 𝓕⁻ (low u.β h ε v) x

theorem loc_eq (he : 0 < ε) (hF : u.Compatible (turn*ε) F)
    (h : ℝ) (v : Signal) (x : Plane) :
    (F.θ x:ℂ)*inverseIntegral (filterSpectrum F.β h v) x = u.localized ε h v x := by
  rw [u.spectrum he hF,hF.2,localized,Real.fourierInv_eq',inverseIntegral]
  apply congrArg (fun y => (u.t x:ℂ)*y)
  apply integral_congr_ae
  filter_upwards with ξ
  rw [posPhase,real_inner_comm x ξ,smul_eq_mul] <;> rfl

theorem loc_cont (he : 0 < ε) (hh : 0 < h) (v : Signal) :
    Continuous (u.localized ε h v) :=
  u.θ.continuous.mul (VectorFourier.fourierIntegral_continuous (L := -innerₗ Plane)
    Real.continuous_fourierChar continuous_inner.neg (Helmholtz.P1Low.low_bound u.β hh he v).1)

theorem loc_zero (ε h : ℝ) (v : Signal) (x : Plane) (hx : 2 ≤ ‖x‖) :
    u.localized ε h v x = 0 := by
  change (u.t x:ℂ)*_ = 0
  rw [u.cut.2.2.2.2 x hx,Complex.ofReal_zero,zero_mul]

theorem test_eq (he : 0 < ε) (hF : u.Compatible (turn*ε) F)
    (hh : 0 < h) (v : Signal) :
    (F.test h v : Plane → ℂ) =ᵐ[volume] u.localized ε h v := by
  have hfreq : (fun ξ => physicalFrame (F.B h v) ξ) =ᵐ[volume] filterSpectrum F.β h v :=
    F.action h hh v
  have hrep := physical_inverse (F.B h v) ((spectrum_l1 F.flat hh v).congr hfreq.symm)
  filter_upwards [F.space (F.B h v),hrep] with x hx hy
  rw [FilterChoice.test,hx,hy,← u.loc_eq he hF h v x]
  apply congrArg (fun z => (F.θ x:ℂ)*z)
  apply integral_congr_ae
  filter_upwards [hfreq] with ξ hξ
  rw [hξ]

theorem test_divided {m n : ℝ → Plane → ℝ} (he : 0 < ε)
    (hF : u.Compatible (turn*ε) F) (hh : 0 < h) (v : Signal) :
    ∀ᵐ y : Plane, F.test h v y / ((Real.sqrt (m h y*n h y):ℝ):ℂ) =
      divided m n u.θ u.β ε h v y := by
  filter_upwards [u.test_eq he hF hh v] with y hy
  rw [hy,localized,divided,Helmholtz.P1S4Budget.factor,Helmholtz.P1S4Budget.formula]
  ring

theorem defect_divided {m : ℝ → Plane → ℝ} (he : 0 < ε)
    (hF : u.Compatible (turn*ε) F) {h : ℝ} (v : Signal)
    (hp : ∀ x, (p x:ℂ) = (F.θ x:ℂ)*inverseIntegral (filterSpectrum F.β h v) x)
    (x : Plane) :
    ((p x / m h x:ℝ):ℂ) = first m u.θ u.β ε h v x := by
  rw [Complex.ofReal_div,hp,u.loc_eq he hF,localized,first]
  ring

end Shape
end Helmholtz.Nontrapping.ShellGain.Causal
end
