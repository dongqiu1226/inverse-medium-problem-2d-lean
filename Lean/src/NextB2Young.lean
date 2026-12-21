import HourECharts
import Helmholtz.P1S5Young
import Helmholtz.P1S5RieszUpper
import Helmholtz.P1S5MultiplierSymbol

/-! main.tex, lines 1704–1718. Real scalar estimates in the Fourier
variables for the commutator caused by the extra reciprocal weight
in NormalRegularityE. The L² integrability of the output is derived,
so an a priori Sobolev estimate on the error is not needed. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Filter Set
open scoped Real
set_option maxHeartbeats 1700000

abbrev Majorant := Plane → ℝ

structure Total (u : Majorant) (A : ℝ) : Prop where
  nonneg : ∀ ξ, 0 ≤ u ξ
  meas : Measurable u
  int : Integrable u
  bound : (∫ ξ, u ξ) ≤ A

structure Square (u : Majorant) (A : ℝ) : Prop where
  nonneg : ∀ ξ, 0 ≤ u ξ
  meas : Measurable u
  int : Integrable (fun ξ => (u ξ)^2)
  pos : 0 ≤ A
  bound : (∫ ξ, (u ξ)^2) ≤ A^2

variable {K L u v z : Majorant} {A B C : ℝ}

theorem Total.pos (hk : Total K A) : 0 ≤ A :=
  (integral_nonneg hk.nonneg).trans hk.bound

theorem Square.enlarge (hu : Square u A) (h : A ≤ B) : Square u B :=
  ⟨hu.nonneg,hu.meas,hu.int,hu.pos.trans h,
    hu.bound.trans (pow_le_pow_left₀ hu.pos h 2)⟩

theorem Square.transfer (hu : Square u A) (hz : ∀ x, 0 ≤ z x)
    (hm : Measurable z) (h : ∀ᵐ x, z x ≤ u x) : Square z A := by
  have hh : ∀ᵐ x, (z x)^2 ≤ (u x)^2 :=
    h.mono fun x hx => pow_le_pow_left₀ (hz x) hx 2
  have hi := hu.int.mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => sq_nonneg (z x)) hh
  exact ⟨hz,hm,hi,hu.pos,(integral_mono_ae hi hu.int hh).trans hu.bound⟩

theorem Square.scale (hu : Square u A) (hc : 0 ≤ C) :
    Square (fun ξ => C*u ξ) (C*A) := by
  have he : (fun ξ => (C*u ξ)^2) = fun ξ => C^2*(u ξ)^2 :=
    funext fun _ => mul_pow _ _ _
  refine ⟨fun ξ => mul_nonneg hc (hu.nonneg ξ),measurable_const.mul hu.meas,
    by rw [he];exact hu.int.const_mul _,mul_nonneg hc hu.pos,?_⟩
  rw [he,integral_const_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left hu.bound (sq_nonneg C)

theorem Square.add (hu : Square u A) (hv : Square v B) :
    Square (fun ξ => u ξ+v ξ) (A+B) := by
  obtain ⟨hi,hb⟩ := csE hu.meas hv.meas hu.int hv.int hu.pos hv.pos hu.bound hv.bound
  have he : (fun ξ => (u ξ+v ξ)^2) =
      fun ξ => (u ξ)^2+(v ξ)^2+2*(u ξ*v ξ) := by funext ξ; ring
  have hi' := hu.int.fun_add hv.int
  refine ⟨fun ξ => add_nonneg (hu.nonneg ξ) (hv.nonneg ξ),hu.meas.add hv.meas,
    by rw [he];exact hi'.fun_add (hi.const_mul _),add_nonneg hu.pos hv.pos,?_⟩
  rw [he,integral_add hi' (hi.const_mul _),integral_add hu.int hv.int,integral_const_mul]
  linarith [hu.bound,hv.bound]

def average (K u : Majorant) (ξ : Plane) := ∫ z, K z*u (ξ-z)

theorem average_meas (hk : Measurable K) (hu : Measurable u) :
    Measurable (average K u) := by
  have hm : Measurable (fun p : Plane × Plane => K p.2*u (p.1-p.2)) :=
    (hk.comp measurable_snd).mul (hu.comp (measurable_fst.sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem average_swap (K u : Majorant) (ξ : Plane) :
    average K u ξ = ∫ z, K (ξ-z)*u z := by
  rw [average,← integral_sub_left_eq_self (fun z => K z*u (ξ-z)) volume ξ]
  simp only [sub_sub_cancel]

theorem Total.average (hk : Total K A) (hu : Square u B) :
    Square (average K u) ((1+A)*B) := by
  let mul := ContinuousLinearMap.mul ℝ ℝ
  let Q := fun x => ∫ y, K y*(u (x-y))^2
  have hq : Integrable Q := hk.int.integrable_convolution mul hu.int
  have he : (∫ x, Q x) = (∫ y, K y)*(∫ z, (u z)^2) :=
    integral_convolution mul hk.int hu.int
  have ha := hk.pos
  have hb := hu.pos
  have hp (x) : 0 ≤ Helmholtz.Simple.Upper.HalfOrder.average K u x :=
    integral_nonneg fun z => mul_nonneg (hk.nonneg z) (hu.nonneg _)
  have hle : ∀ᵐ x, (Helmholtz.Simple.Upper.HalfOrder.average K u x)^2 ≤ (1+A)*Q x := by
    filter_upwards [hk.int.ae_convolution_exists mul hu.int] with x hx
    have hm : Integrable (fun z => K z*(u (x-z))^2) := hx
    have h₁ := P1S5Young.average_square (hp x) hk.nonneg (fun z => hu.nonneg (x-z))
      hk.int hm rfl (show Helmholtz.Simple.Upper.HalfOrder.average K u x ≤ 0 + ∫ z, K z*u (x-z) by rw [zero_add];exact le_rfl)
    rw [zero_pow (by decide),zero_add] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hk.bound)
      (integral_nonneg fun z => mul_nonneg (hk.nonneg z) (sq_nonneg _)))
  have hm := average_meas hk.meas hu.meas
  have hi := (hq.const_mul (1+A)).mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) hle
  refine ⟨hp,hm,hi,by positivity,(integral_mono_ae hi (hq.const_mul _) hle).trans ?_⟩
  rw [integral_const_mul,he,mul_pow,sq (1+A),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hk.bound.trans (le_add_of_nonneg_left zero_le_one)) hu.bound
      (integral_nonneg fun _ => sq_nonneg _) (by positivity)) (by positivity)

def rootMass (w : Majorant) (F : SpectrumE) (ξ : Plane) :=
  Real.sqrt (w ξ)*‖F ξ‖

theorem root_iff {w : Majorant} {F : SpectrumE} (hw : Measurable w)
    (hp : ∀ x, 0 ≤ w x) (hf : Measurable F) :
    Square (rootMass w F) A ↔ MassE F w A := by
  have he : (fun ξ => (rootMass w F ξ)^2) = fun ξ => w ξ*‖F ξ‖^2 := by
    funext ξ
    rw [rootMass,mul_pow,Real.sq_sqrt (hp ξ)]
  constructor
  · intro h
    exact ⟨h.pos,hf,by rw [← he];exact h.int,by rw [← he];exact h.bound⟩
  intro h
  refine ⟨fun ξ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _),
    hw.sqrt.mul hf.norm,?_,h.pos,?_⟩
  · rw [he];exact h.int
  · rw [he];exact h.bound

theorem positive_iff {F : SpectrumE} (hf : Measurable F) :
    Square (rootMass positiveE F) A ↔ MassE F positiveE A :=
  root_iff weight_continuous.measurable (fun x => (weightE_pos x).le) hf

theorem negative_iff {F : SpectrumE} (hf : Measurable F) :
    Square (rootMass negativeE F) A ↔ MassE F negativeE A :=
  root_iff weight_continuous.measurable.inv (fun x => inv_nonneg.mpr (weightE_pos x).le) hf

end Helmholtz.Simple.Upper.HalfOrder
end
