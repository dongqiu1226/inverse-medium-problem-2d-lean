import HourEHalf

/-! The same inverse Fourier integral supplies the pointwise and
the L² realizations. All extension and linearity assertions are
within the integrable, square-integrable class. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.Nontrapping (Signal signal_energy fourier_ae)
open MeasureTheory Set Filter FourierTransform
open scoped Real
set_option maxHeartbeats 2000000

variable {F G : SpectrumE} {A B R : ℝ}

def inverseE (F : SpectrumE) (x : Plane) := (𝓕⁻ F x).re

theorem inverseE_add (hf : Integrable F) (hg : Integrable G) (x : Plane) :
    inverseE (F+G) x = inverseE F x + inverseE G x := by
  have h : 𝓕 (F+G) = 𝓕 F + 𝓕 G :=
    VectorFourier.fourierIntegral_add Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf hg
  simp only [inverseE,Real.fourierInv_eq_fourier_neg,h,Pi.add_apply,Complex.add_re]

theorem inverseE_smul (r : ℝ) (F : SpectrumE) (x : Plane) :
    inverseE (r • F) x = r • inverseE F x := by
  have h : 𝓕 (r • F) = r • 𝓕 F := by
    funext ξ
    rw [Pi.smul_apply,Real.fourier_eq',Real.fourier_eq',← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun v => smul_comm (Complex.exp (((-2*π*inner ℝ v ξ:ℝ):ℂ)*Complex.I)) r (F v))
  simp only [inverseE,Real.fourierInv_eq_fourier_neg,h,Pi.smul_apply,Complex.smul_re]

theorem inverseE_sub (hf : Integrable F) (hg : Integrable G) (x : Plane) :
    inverseE (F-G) x = inverseE F x - inverseE G x := by
  rw [sub_eq_add_neg,show -G = (-1:ℝ) • G by simp,
    inverseE_add hf (hg.smul (-1:ℝ)),inverseE_smul,neg_one_smul,sub_eq_add_neg]

theorem inverseE_sup (hr : 0 < R) (hf : MassE F positiveE A)
    (hs : ∀ ξ, R ≤ ‖ξ‖ → F ξ = 0) (x : Plane) :
    ‖inverseE F x‖ ≤ bernsteinE*R^((1:ℝ)/2)*A := by
  unfold inverseE
  rw [Real.norm_eq_abs,Real.fourierInv_eq_fourier_neg]
  exact (Complex.abs_re_le_norm _).trans
    ((VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ Plane) F (-x)).trans (energyE_sup hr hf hs).2)

theorem MassE.plain (hf : MassE F positiveE A) :
    Integrable (fun ξ => ‖F ξ‖^2) ∧ (∫ ξ, ‖F ξ‖^2) ≤ A^2 := by
  have h (ξ : Plane) : ‖F ξ‖^2 ≤ positiveE ξ*‖F ξ‖^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (weight_one ξ)
  have hi := hf.int.mono_nonneg (hf.meas.norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall h)
  exact ⟨hi,(integral_mono hi hf.int h).trans hf.bound⟩

theorem inverseE_mem (hf : Integrable F) (hi : Integrable (fun ξ => ‖F ξ‖^2))
    (hm : Measurable F) :
    ∃ v : Contrast, (v : Plane → ℝ) =ᵐ[volume] inverseE F ∧
      ‖v‖^2 ≤ ∫ ξ, ‖F ξ‖^2 := by
  let g := fun ξ => F (-ξ)
  have hg : Measurable g := hm.comp continuous_neg.measurable
  have hj : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr hi.comp_neg
  let u : Signal := hj.toLp g
  have hu : (u : Plane → ℂ) =ᵐ[volume] g := hj.coeFn_toLp
  let v := Complex.reCLM.compLp (𝓕 u : Signal)
  have hv : (v : Plane → ℝ) =ᵐ[volume] fun x => ((𝓕 u : Signal) x).re :=
    Complex.reCLM.coeFn_compLp _
  refine ⟨v,?_,?_⟩
  · filter_upwards [hv,fourier_ae u (hf.comp_neg.congr hu.symm)] with x hx hy
    rw [hx,hy,Real.fourier_congr_ae hu,inverseE,Real.fourierInv_eq_fourier_comp_neg] <;> rfl
  have hh : ‖v‖^2 ≤ ‖(𝓕 u : Signal)‖^2 := by
    rw [normRealE,signal_energy]
    refine integral_mono_ae ((memLp_two_iff_integrable_sq
      (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v))
      (Lp.memLp (𝓕 u : Signal)).norm.integrable_sq ?_
    filter_upwards [hv] with x hx
    rw [hx,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  refine hh.trans_eq ?_
  rw [Lp.norm_fourier_eq,signal_energy,← integral_neg_eq_self (fun ξ => ‖F ξ‖^2) volume]
  exact integral_congr_ae (hu.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)

def inverseVectorE (F : SpectrumE) (hi : Integrable F)
    (hs : Integrable (fun ξ => ‖F ξ‖^2)) (hm : Measurable F) : Contrast :=
  Classical.choose (inverseE_mem hi hs hm)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure SpectralMapE (V : Type*) [AddCommGroup V] [Module ℝ V] where
  op : V →ₗ[ℝ] SpectrumE
  smooth : ∀ v, Measurable (op v)
  first : ∀ v, Integrable (op v)
  second : ∀ v, Integrable (fun ξ => ‖op v ξ‖^2)

def SpectralMapE.eval (T : SpectralMapE V) (x : Plane) : V →ₗ[ℝ] ℝ where
  toFun v := inverseE (T.op v) x
  map_add' := by intro u v; rw [map_add,inverseE_add (T.first u) (T.first v)]
  map_smul' := by intro c v; rw [map_smul,inverseE_smul] <;> rfl

def SpectralMapE.vector (T : SpectralMapE V) (v : V) :=
  inverseVectorE _ (T.first v) (T.second v) (T.smooth v)

theorem SpectralMapE.rep (T : SpectralMapE V) (v : V) :
    (T.vector v : Plane → ℝ) =ᵐ[volume] (fun x => T.eval x v) ∧
      ‖T.vector v‖^2 ≤ ∫ ξ, ‖T.op v ξ‖^2 :=
  Classical.choose_spec (inverseE_mem (T.first v) (T.second v) (T.smooth v))

def SpectralMapE.project (T : SpectralMapE V) : V →ₗ[ℝ] Contrast where
  toFun := T.vector
  map_add' := by
    intro u v
    apply Lp.ext
    filter_upwards [(T.rep (u+v)).1,(T.rep u).1,(T.rep v).1,
      Lp.coeFn_add (T.vector u) (T.vector v)] with x hx hy hz ht
    rw [hx,ht,Pi.add_apply,hy,hz,map_add]
  map_smul' := by
    intro c v
    change T.vector (c • v) = c • T.vector v
    apply Lp.ext
    filter_upwards [(T.rep (c • v)).1,(T.rep v).1,
      Lp.coeFn_smul c (T.vector v)] with x hx hy hz
    rw [hx,hz,Pi.smul_apply,hy,map_smul]

theorem SpectralMapE.middle (T : SpectralMapE V) {v : V}
    (hn : MassE (T.op v) negativeE A) (hp : MassE (T.op v) positiveE B) :
    ‖T.project v‖ ≤ Real.sqrt (A*B) := by
  apply Real.le_sqrt_of_sq_le
  exact (T.rep v).2.trans (energyE_middle hn hp).2

end Helmholtz.Simple.Upper
end
