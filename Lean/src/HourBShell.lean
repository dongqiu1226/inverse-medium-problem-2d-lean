import HourBFlux

/-! Separate the actual outgoing Green kernel. The two rapidly oscillating
terms differ by the constant −i and by the orders k^(1/2) and k^(-1/2).
Only one Hankel coefficient needs directional bounds. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB
open Helmholtz.Direct.Comparison (freeField freeKernel)
open Helmholtz.Simple.PhaseLift (wave_add)
open MeasureTheory Set Filter Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 2200000

variable {g v : Amplitude} {χ : ScalarField} {L k A B : ℝ} {Y : Velocity}
  {S : Set Plane} {p : Beam} {d : Transport} {H : Profile} {x z : Plane}

theorem increase_jet {j : ℕ} (h : jetBound Y S j A g) (hab : A ≤ B) :
    jetBound Y S j B g := by
  induction j generalizing g with
  | zero => exact fun z hz ↦ (h z hz).trans hab
  | succ j ih =>
    exact ⟨fun z hz ↦ ⟨(h.1 z hz).1.trans hab,(h.1 z hz).2⟩,ih h.2⟩

theorem rotate_jet {j : ℕ} (ho : IsOpen S) (h : jetBound Y S j A g)
    (he : ∀ z ∈ S, v z = -Complex.I*g z) : jetBound Y S j A v := by
  induction j generalizing g v with
  | zero =>
    intro z hz
    rw [he z hz,norm_mul,norm_neg,Complex.norm_I,one_mul]
    exact h z hz
  | succ j ih =>
    have hd (z : Plane) (hz : z ∈ S) : v =ᶠ[𝓝 z] fun y ↦ -Complex.I*g y :=
      Filter.eventually_of_mem (ho.mem_nhds hz) fun y hy ↦ he y hy
    refine ⟨?_,ih h.2 ?_⟩
    · intro z hz
      refine ⟨?_,(contDiffAt_const.mul (h.1 z hz).2).congr_of_eventuallyEq (hd z hz)⟩
      rw [he z hz,norm_mul,norm_neg,Complex.norm_I,one_mul]
      exact (h.1 z hz).1
    intro z hz
    have h₁ := ((h.1 z hz).2.differentiableAt one_ne_zero).hasFDerivAt
    rw [alongY,(hd z hz).fderiv_eq,(h₁.const_mul (-Complex.I)).fderiv] <;> rfl

def totalPhase (p : Beam) (x z : Plane) := p.φ z + ‖z-x‖
def shellFactor (χ : ScalarField) (H : Profile) (k : ℝ) (x z : Plane) :=
  PhaseLift.wave (π/4-k*‖z-x‖) * (-outerTerm χ (freeKernel H k x) z) / (Real.sqrt k:ℂ)
def rotated (f : Amplitude) : Amplitude := fun z ↦ -Complex.I*f z

theorem factor_support (χ : ScalarField) (H : Profile) (k : ℝ) (x : Plane) :
    tsupport (shellFactor χ H k x) ⊆ active χ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra h
  exact hz (by simp [shellFactor,inactive_term h])

theorem rotated_support (f : Amplitude) : tsupport (rotated f) ⊆ tsupport f := by
  apply closure_mono
  intro z hz he
  exact hz (by simp [rotated,show f z = 0 from he])

theorem phase_split (k : ℝ) (p : Beam) (x z : Plane) :
    Helmholtz.Paper.WKB.oscillation k (totalPhase p x) z * PhaseLift.wave (π/4-k*‖z-x‖) =
      PhaseLift.wave (k*p.φ z+π/4) := by
  have he : Helmholtz.Paper.WKB.oscillation k (totalPhase p x) z = PhaseLift.wave (k*(p.φ z+‖z-x‖)) := by
    unfold Helmholtz.Paper.WKB.oscillation totalPhase PhaseLift.wave
    congr 1
    push_cast
    ring
  rw [he,← wave_add]
  congr 1
  ring

theorem separate_scales (hk : 0 < k) (a b w f : ℂ) :
    w * (a+b/(Complex.I*(k:ℂ))) * f =
      (Real.sqrt k:ℂ) * (w*a*f/(Real.sqrt k:ℂ)) +
      w*b*(-Complex.I)*f/(Real.sqrt k:ℂ)/(Real.sqrt k:ℂ) := by
  have hs : (Real.sqrt k:ℂ)^2 = (k:ℂ) := by exact_mod_cast Real.sq_sqrt hk.le
  have hp : (Real.sqrt k:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hk).ne'
  have e (u : ℂ) : u/(Real.sqrt k:ℂ)/(Real.sqrt k:ℂ) = u/(k:ℂ) := by
    rw [div_div,← sq,hs]
  rw [e,mul_div_cancel₀ _ hp,div_eq_mul_inv b,mul_inv,Complex.inv_I]
  ring

def oscillatory (p : Beam) (x : Plane) (k : ℝ) (a f : Amplitude) : Amplitude :=
  fun z ↦ Helmholtz.Paper.WKB.oscillation k (totalPhase p x) z * (a*f) z

theorem split_integrand (hk : 0 < k) (p : Beam) (d : Transport) (χ : ScalarField)
    (H : Profile) (x z : Plane) :
    -(p.field d k z * outerTerm χ (freeKernel H k x) z) =
      (Real.sqrt k:ℂ) * oscillatory p x k (asComplex p.a) (shellFactor χ H k x) z +
      oscillatory p x k (asComplex (p.smoothed d k)) (rotated (shellFactor χ H k x)) z /
        (Real.sqrt k:ℂ) := by
  rw [← mul_neg]
  unfold Beam.field ansatz PhaseLift.Single.wkb
  rw [separate_scales hk,← phase_split k p x z]
  simp only [oscillatory,asComplex,Pi.mul_apply,rotated,shellFactor]
  ring

theorem shell_integrable {j l : ℕ} (ho : IsOpen S) (hs : tsupport g ⊆ S)
    (hK : HasCompactSupport g) (hφ : ContDiffOn ℝ 1 (totalPhase p x) S)
    (ha : jetBound Y S (j+1) A v) (hg : jetBound Y S (l+1) B g) :
    IntegrableOn (oscillatory p x k v g) S := by
  have h₁ : ContinuousOn g S :=
    fun z hz ↦ (hg.1 z hz).2.continuousAt.continuousWithinAt
  have h₂ : ContinuousOn v S :=
    fun z hz ↦ (ha.1 z hz).2.continuousAt.continuousWithinAt
  have h₃ : ContinuousOn (Helmholtz.Paper.WKB.oscillation k (totalPhase p x)) S := by
    unfold Helmholtz.Paper.WKB.oscillation
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hφ.continuousOn))
  refine (active_integrable (g:=oscillatory p x k v g) ho hK hs
    (h₃.mul (h₂.mul h₁)) ?_).integrableOn
  intro z hz
  simp [oscillatory,image_eq_zero_of_notMem_tsupport hz]

theorem kernel_smooth (hr : Relations H) (hk : 0 < k) (hx : z ≠ x) :
    LocalC (freeKernel H k x) z := by
  have hm : ∀ᶠ y in 𝓝 z, y ≠ x :=
    isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({x} : Set Plane)ᶜ from hx)
  filter_upwards [hm,radius_smooth hx] with y hy h
  have ht : k*radialDist x y ∈ Ioi 0 := mul_pos hk (norm_sub_pos_iff.mpr hy)
  exact contDiffAt_const.mul (((hankel_smooth hr).contDiffAt
    (isOpen_Ioi.mem_nhds ht)).comp y (contDiffAt_const.mul h))

#print axioms split_integrand
#print axioms kernel_smooth
end Helmholtz.Simple.Upper.Defect
end
