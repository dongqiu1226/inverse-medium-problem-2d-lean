import CloseBranch
import Helmholtz.GrafTransfer

/-! Lines 637–659. The free-space modes, tail series and coefficient
budget are constructed here, not supplied by the model of the medium.
The cutoff resolvent identities and wave operators remain analytic inputs. -/
noncomputable section
open Set MeasureTheory
open scoped Real
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Acoustic
open Helmholtz.ScatteringPhysical Helmholtz.Continuation.GrafDensity
namespace Helmholtz.Continuation.Original.Sobolev

local instance realBranchAngle : Fact (0 < 2 * π) := ⟨by positivity⟩
local notation "Pt" => Helmholtz.Data.Plane
variable {D Y X Z Q R : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
  {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {datum : ℂ → ℂ → ℂ} {A T : ℝ}

def modeBudget (μ ν : Measure ℂ) (C : ℝ) :=
  max (2*C*Real.sqrt (μ.real Set.univ))
    (2*Real.sqrt (μ.real Set.univ)*Real.sqrt (ν.real Set.univ))

/-- The free response is only required on cutoff sources from solutions
of the interior pencil. No truncation order or target accuracy occurs. -/
def ResolventAt (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (m : WaveModel D Y X Z Coeff Q R realise datum A T)
    (M : Angle → Coeff) (H : ℝ → ℕ → ℂ) (k B L : ℝ) : Prop :=
  ∃ (P₁ P₂ : Z →L[ℂ] Lp ℂ 2 μ) (R₀ : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν)
    (V W : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (S : (Lp ℂ 2 ν × Lp ℂ 2 ν) →L[ℂ] Coeff) (Cᵣ : ℝ),
    0 ≤ Cᵣ ∧ 2*‖P₁‖+‖P₂‖ ≤ B ∧ ‖S‖*(1+‖W‖)*(1+Cᵣ*‖V‖) ≤ L ∧
    (∀ z, k*‖R₀ z‖ ≤ Cᵣ*‖z‖) ∧
    (∀ g, standard M g = transfer k R₀ V W S (herglotz ν k g)) ∧
    ∀ u : Z, m.lap₆ u - (k:ℂ)^2 • m.N₆ u = 0 →
      ∃ v : Lp ℂ 2 ν, m.cut u = transfer k R₀ V W S v ∧
        ∀ᵐ x ∂ν, v x = ∫ y, (outgoingFactor * H (k*‖x-y‖) 0) *
          cutoffSource P₁ P₂ u y ∂μ

theorem prepared_of_resolvent
    (m : WaveModel D Y X Z Coeff Q R realise datum A T)
    (M : ℝ → Angle → Coeff) {H : ℝ → ℕ → ℂ} {ρ K C B L : ℝ}
    (hρ : 0 < ρ) (hK : 0 < K) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ann : ∀ᵐ y ∂μ, 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5) (disk : ∀ᵐ x ∂ν, ‖x‖ ≤ 9/8)
    (hh : ∀ k ∈ Icc (ρ*K) K, HankelData H k C ∧ PolarGraf H k ∧
      ∀ j, AEStronglyMeasurable (fun y : ℂ => H (k*‖y‖) j) μ)
    (ht : ∀ k ∈ Icc (ρ*K) K, ResolventAt μ ν m (M k) H k B L) :
    Prepared (Lp ℂ 2 ν) m (fun k => standard (M k)) ρ K (B*A) (modeBudget μ ν C) C L := by
  intro ξ u sol k hk
  have kp := (mul_pos hρ hK).trans_le hk.1
  obtain ⟨P₁,P₂,R₀,V,W,S,Cᵣ,hCr,hB,hL,hR,total,free⟩ := ht k hk
  obtain ⟨v,factor,green⟩ := free (u k) (sol.2.2.1 k)
  obtain ⟨hH,hg,meas⟩ := hh k hk
  let s := cutoffSource P₁ P₂ (u k)
  let modes := fourierModes s v hH kp hC hg ann disk meas green
  refine ⟨⟨‖s‖,v,transfer k R₀ V W S,herglotz ν k,H,hH,?_,factor,total,?_,?_⟩⟩
  · have hx : 0 ≤ Helmholtz.Continuation.amplitude ξ := (Real.exp_pos _).le
    have hu : ‖u k‖ ≤ A*(1+k)^3*Helmholtz.Continuation.amplitude ξ := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg kp.le,
        Complex.ofReal_im,abs_zero,mul_zero,Real.exp_zero,mul_one] using sol.2.2.2 k
    rw [Real.norm_of_nonneg (norm_nonneg s),Real.norm_of_nonneg hx]
    exact (source_estimate P₁ P₂ (u k) hu).trans
      ((mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ A*(1+k)^3*Helmholtz.Continuation.amplitude ξ)).trans_eq
        (by ring))
  · intro g
    exact (transfer_bound k R₀ V W S kp.le hCr hR v (herglotz ν k g)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (by positivity))
        (norm_nonneg _))
  · intro n _ _
    rw [Real.norm_of_nonneg (norm_nonneg s)]
    exact modes.truncation (by norm_num) hC (le_max_left _ _) (le_max_right _ _)
      hH hρ hK hk.1 n

/-- One wave model and one family of total fields per datum and medium.
The same real-axis fields work simultaneously for all upper endpoints. -/
theorem physical_from_resolvent {S : Set Medium} {F : Forward} {k₀ : ℝ}
    (hk : 0 < k₀) (fc : ∀ a ∈ S, ContinuousOn (F a) (Ioi 0))
    (G : ℝ → Pt → Pt → ℂ)
    (sym : ∀ k : ℝ, 0 < k → ∀ x y, G k x y = G k y x)
    (hg : ∀ k : ℝ, 0 < k → Integrable (Function.uncurry (G k))
      (Helmholtz.ScatteringPhysical.diskMeasure.prod Helmholtz.ScatteringPhysical.diskMeasure))
    (ann : ∀ᵐ y ∂μ, 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5) (disk : ∀ᵐ x ∂ν, ‖x‖ ≤ 9/8)
    (H : ℝ → ℕ → ℂ)
    (hH : ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ t, HankelData H k C ∧ PolarGraf H k ∧
      ∀ j, AEStronglyMeasurable (fun y : ℂ => H (k*‖y‖) j) μ)
    (data : ∀ t : ℝ, 0 < t → ∃ A T B L : ℝ, 0 ≤ A ∧ 0 ≤ T ∧ 0 ≤ B ∧ 0 ≤ L ∧
      ∀ a ∈ S, ∀ datum : ℂ → ℂ → ℂ, datum = H₁ ∨ datum = H₂ →
        ∃ (m : WaveModel D Y X Z Coeff Q R realise datum A T) (M : ℝ → Angle → Coeff),
          ∀ k ≥ t, ResolventAt μ ν m (M k) H k B L ∧ MemLp (M k) 2 σ ∧
            ∃ v : ℝ → Pt → ℂ, VolumeSolution k a v (G k) ∧ represents k v (F a k) ∧
              ∀ θ, SameDisk (realise (onAngles (M k) θ)) (fun x => field k v θ (chart.symm x))) :
    PhysicalBranches S F k₀ := by
  apply branches_from_wave_models (D:=D) (Y:=Y) (X:=X) (Z:=Z) (Q:=Q) (R:=R)
    (E:=Lp ℂ 2 ν) hk fc G sym hg
  intro ρ hρ _
  obtain ⟨C,hc,hh⟩ := hH (ρ*k₀) (mul_pos hρ hk)
  obtain ⟨A,T,B,L,hA,hT,hB,hL,model⟩ := data (ρ*k₀) (mul_pos hρ hk)
  refine ⟨A,T,B*A,modeBudget μ ν C,C,L,hA,hT,mul_nonneg hB hA,
    le_trans (by positivity : 0 ≤ 2*C*Real.sqrt (μ.real Set.univ)) (le_max_left _ _),
    hc,hL,?_⟩
  intro a ha datum hd K hK
  obtain ⟨m,M,fields⟩ := model a ha datum hd
  have low {k : ℝ} (h : k ∈ Icc (ρ*K) K) : ρ*k₀ ≤ k :=
    (mul_le_mul_of_nonneg_left hK hρ.le).trans h.1
  exact ⟨m,M,prepared_of_resolvent m M hρ (hk.trans_le hK) hA hc ann disk
    (fun k h => hh k (low h)) (fun k h => (fields k (low h)).1),
    fun k h => (fields k (low h)).2⟩

end Helmholtz.Continuation.Original.Sobolev
end
