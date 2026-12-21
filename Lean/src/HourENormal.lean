import HourEKernelBounds

/-! Physical normal-operator error. Regularity is required only for
the gradient of the potential difference. The potential itself need
not be square integrable at infinity. The origin in the Fourier plane
is removed on a null set before the homogeneous multiplier cancels. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.Paper.Stationary.Polar (normalApply)
open Helmholtz.Nontrapping (mediumDifference)
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open MeasureTheory Set Filter FourierTransform
open scoped Real
set_option maxHeartbeats 2300000

variable {s : Survey} {S : Set Medium} {a b : Medium} {A C : ℝ} {F G : SpectrumE}

theorem squared_modulusE (ξ : Plane) :
    ‖modulusE ξ‖^2 = ‖dSymbolE 0 ξ‖^2 + ‖dSymbolE 1 ξ‖^2 := by
  simp only [modulusE,dSymbolE,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]
  nlinarith only [congrArg (fun z : ℝ => (2*π)^2*z) (plane_square ξ)]

def primitiveErrorE (F G : SpectrumE) (ξ : Plane) := F ξ/modulusE ξ-G ξ

/-- The same weighted orthogonal identity handles the data and the
lower-order remainder. No full H^(3/2) estimate is an input. -/
theorem directionalE_mass {D : Fin 2 → SpectrumE}
    (hf : Measurable F) (ha : 0 ≤ A)
    (h : ∀ j : Fin 2, MassE (D j) positiveE (A/2))
    (he : ∀ᵐ ξ ∂(volume : Measure Plane), ‖F ξ‖^2 =
      ‖D 0 ξ‖^2 + ‖D 1 ξ‖^2) : MassE F positiveE A := by
  let ρ := fun j ξ => positiveE ξ*‖D j ξ‖^2
  have hv : (fun ξ => positiveE ξ*‖F ξ‖^2) =ᵐ[volume] fun ξ => ρ 0 ξ + ρ 1 ξ := by
    filter_upwards [he] with ξ hx
    rw [hx,mul_add] <;> rfl
  refine ⟨ha,hf,((h 0).int.add (h 1).int).congr hv.symm,?_⟩
  rw [integral_congr_ae hv,integral_add (h 0).int (h 1).int]
  exact (add_le_add (h 0).bound (h 1).bound).trans (by nlinarith [sq_nonneg A])

theorem DifferentiatedE.high {e : EndpointE s C} {k : MultiplierProbe s.D C}
    {p : BackprojectionE s a C e k} {w : Phase} {r : RieszRowsE s a C}
    (h : DifferentiatedE p w r) (hc : 0 < C) :
    MassE (p.filter.op (e.read w)) positiveE (C*sobOne (period s.b) w) := by
  refine directionalE_mass (D:=fun j => 𝓕 (h.D j)) (p.filter.low (e.read w)).meas
    (mul_nonneg hc.le (Real.sqrt_nonneg _)) h.half ?_
  filter_upwards with ξ
  change ‖(modulusE*𝓕 (p.spatial (e.read w))) ξ‖^2 =
    ‖𝓕 (h.D 0) ξ‖^2 + ‖𝓕 (h.D 1) ξ‖^2
  rw [h.derivative 0,h.derivative 1]
  simp only [Pi.mul_apply,norm_mul,mul_pow,squared_modulusE,add_mul]

theorem normalE_split (hf : Measurable F) (hg : Measurable G) (ha : 0 ≤ A)
    (h : ∀ j : Fin 2, MassE (dSymbolE j*primitiveErrorE F G) positiveE (A/2)) :
    MassE (F-modulusE*G) positiveE A := by
  have hm : Measurable (F-modulusE*G) :=
    hf.sub ((show Continuous modulusE by unfold modulusE; fun_prop).measurable.mul hg)
  refine directionalE_mass hm ha h ?_
  filter_upwards [show ∀ᵐ ξ : Plane, ξ ≠ 0 from ae_iff.mpr (by simp)] with ξ hξ
  have hn := norm_pos_iff.mpr hξ
  have hp : modulusE ξ ≠ 0 := by
    unfold modulusE
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hh : (F-modulusE*G) ξ = modulusE ξ*primitiveErrorE F G ξ := by
    unfold primitiveErrorE
    rw [Pi.sub_apply,Pi.mul_apply,mul_sub,mul_div_cancel₀ _ hp]
  rw [hh]
  simp only [Pi.mul_apply,norm_mul,mul_pow,squared_modulusE,add_mul]

def normalSourceE (s : Survey) (a b : Medium) (W : Plane → ℝ) : SpectrumE :=
  fun x => ((W x*normalApply (s.model a) (contrast a b) x:ℝ):ℂ)

/-- Fourier transform of the two derivatives of
I(f) - W N_a f, where I has multiplier (2π|ξ|)⁻¹ in cyclic
coordinates. The scalar normalization is absorbed into W. With
the weight χ/(2ω²) this form of the remainder also contains the
commutator of the order-one multiplier with the extra factor ω⁻¹.
Its half-order estimate on the medium family remains an input. -/
def NormalRegularityE (s : Survey) (a : Medium) (S : Set Medium) (C : ℝ)
    (W : Plane → ℝ) :=
  ∀ b ∈ S, ∀ j : Fin 2, MassE (dSymbolE j*primitiveErrorE (𝓕 (mediumDifference a b))
    (𝓕 (normalSourceE s a b W))) positiveE ((C*weakError a b)/2)

variable {e : EndpointE s C} {k : MultiplierProbe s.D C}

theorem BackprojectionE.split (p : BackprojectionE s a C e k)
    (hs : s.Valid S) (ha : a ∈ S) (hc : 0 < C) (h : DiskChangeE s a)
    (hn : NormalRegularityE s a S C k.W) (hb : b ∈ S) :
    ∃ G, MassE G positiveE (C*weakError a b) ∧
      𝓕 (mediumDifference a b) = p.filter.op (datum s a b) + G := by
  have hu := hn b hb
  have hi : Measurable (𝓕 (mediumDifference a b)) :=
    (VectorFourier.fourierIntegral_continuous (L:=innerₗ Plane)
      Real.continuous_fourierChar continuous_inner
        (Helmholtz.Nontrapping.difference_integrable a b)).measurable
  have he : 𝓕 (p.spatial (datum s a b)) = 𝓕 (normalSourceE s a b k.W) :=
    funext (Real.fourier_congr_ae (p.normal h hs ha b))
  rw [← he] at hu
  have hj := normalE_split hi (p.half (datum s a b)).meas
    (mul_nonneg hc.le (weak_nonneg a b)) hu
  refine ⟨_,hj,?_⟩
  change 𝓕 (mediumDifference a b) = modulusE*𝓕 (p.spatial (datum s a b)) + _
  abel

end Helmholtz.Simple.Upper
end
