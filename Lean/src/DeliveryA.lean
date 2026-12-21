import Helmholtz.ContinuationPair
import Helmholtz.SpectralTaylor

/-!
Theorem 1.1. Convert the Sobolev volume representation and branch hypotheses
of §3 into the exact windows needed by §4, retaining the *same* constants
for all pairs, all upper endpoints and all positive tolerances. The branch
construction, volume identities, radial block operators and a priori bounds
are still mathematical obligations. No stability conclusion is an input.
-/
noncomputable section
open Set MeasureTheory
open scoped Real
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Acoustic
open Helmholtz.ScatteringPhysical Helmholtz.Continuation.GrafDensity
open Helmholtz.Main

namespace Helmholtz.Continuation.Original.Sobolev

local instance deliveryAngle : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {S : Set Medium} {F : Forward} {k₀ K₀ α : ℝ}

/-- The scale constants precede the two media. The branch witnesses are
independent of the error tolerance and the Fourier cutoff. -/
def PhysicalBranches (S : Set Medium) (F : Forward) (k₀ : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
  ∃ A B T η : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ T ∧ 0 < η ∧
  ∀ a ∈ S, ∀ b ∈ S, ∀ K : ℝ, k₀ ≤ K →
    IntegrableOn (mismatch F a b) (Icc (ρ*K) K) ∧
    ∃ (L R : ℝ → Angle → Coeff) (U V : ℂ → ℂ → Coeff),
      Branch U (fun k => standard (L k)) ρ K A B T η ∧
      Branch V (fun k => standard (R k)) ρ K A B T η ∧
      (∀ ξ, SameDisk (realise (U ξ 0)) (H₁ ξ)) ∧
      (∀ ξ, SameDisk (realise (V ξ 0)) (H₂ ξ)) ∧
      (∀ k ∈ Icc (ρ*K) K, MemLp (L k) 2 σ ∧ MemLp (R k) 2 σ) ∧
      (∀ k ∈ Icc (ρ*K) K, ∃ (v w : ℝ → Helmholtz.Data.Plane → ℂ)
          (G : Helmholtz.Data.Plane → Helmholtz.Data.Plane → ℂ),
        (∀ x y, G x y = G y x) ∧ VolumeSolution k a v G ∧ VolumeSolution k b w G ∧
        KernelFinite k a b v w G ∧ represents k v (F a k) ∧ represents k w (F b k) ∧
        (∀ t, SameDisk (realise (onAngles (L k) t)) (fun x => field k v t (chart.symm x))) ∧
        (∀ t, SameDisk (realise (onAngles (R k) t)) (fun x => field k w t (chart.symm x))))

theorem physical_windows (hk : 0 < k₀) (H : PhysicalBranches S F k₀) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C₀ C c : ℝ, 0 ≤ C₀ ∧ 0 < C ∧ 0 < c ∧
      BallWindows S F k₀ ρ C₀ C c := by
  intro ρ hρ hr
  obtain ⟨A,B,T,η,hA,hB,hT,hη,data⟩ := H ρ hρ hr
  obtain ⟨C₀,C,c,h₀,hC,hc,ball⟩ := uniform_sobolev_ball hρ hr hk hA hB hT hη
  refine ⟨C₀,C,c,h₀.le,hC,hc,?_⟩
  intro a ha b hb K δ hK _hd obs
  obtain ⟨hi,L,R,U,V,left,right,hu,hv,hm,sol⟩ := data a ha b hb K hK
  have ltK : ρ*K < K := mul_lt_of_lt_one_left (hk.trans_le hK) hr
  have mean : bandMean (mismatch F a b) (ρ*K) K ≤ δ := by
    refine (div_le_iff₀ (sub_pos.mpr ltK)).mpr ?_
    calc
      _ ≤ ∫ _k in Icc (ρ*K) K, δ :=
        setIntegral_mono_on hi (integrableOn_const measure_Icc_lt_top.ne)
          measurableSet_Icc (fun k h => obs k h)
      _ = δ * (K - ρ*K) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le ltK.le, smul_eq_mul, mul_comm]
  intro N hN
  refine (ball K a b F L R U V hK hi left right hu hv hm sol N hN).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left mean (Real.exp_pos _).le) le_rfl) hC.le

theorem delivery_c11 {P M : ℝ} (hk : 0 < k₀) (hK : k₀ < K₀)
    (hα : 0 < α) (hr : α < 1) (hp : 0 ≤ P) (hm : 0 ≤ M)
    (hf : ∀ u ∈ S, ∀ v ∈ S, derivativeControl (mediumDifference u v) M)
    (hi : ∀ u ∈ S, ∀ v ∈ S, Integrable (priorDensity 2 (mediumProfile u v)))
    (hb : ∀ u ∈ S, ∀ v ∈ S, (∫ x, priorDensity 2 (mediumProfile u v) x) ≤ P^2)
    (r : RadialBlocks S F) (H : PhysicalBranches S F k₀) :
    WindowConclusion S F k₀ K₀ α 2 (4/5) 2 :=
  windows_c11_from_propositions hk hK hα hr hp hm hf hi hb r (physical_windows hk H)

theorem delivery_h52 {P : ℝ} (hk : 0 < k₀) (hK : k₀ < K₀)
    (hα : 0 < α) (hr : α < 1) (hp : 0 ≤ P)
    (hi : ∀ u ∈ S, ∀ v ∈ S, Integrable (priorDensity (5/2) (mediumProfile u v)))
    (hb : ∀ u ∈ S, ∀ v ∈ S, (∫ x, priorDensity (5/2) (mediumProfile u v) x) ≤ P^2)
    (r : RadialBlocks S F) (H : PhysicalBranches S F k₀) :
    WindowConclusion S F k₀ K₀ α (5/2) (3/4) (3/2) :=
  windows_h52_from_propositions hk hK hα hr hp hi hb r (physical_windows hk H)

/-- Full-band and zero-error consequences without assuming stabilityStatement.
The nonnegative data power also covers the case of an exactly zero supremum. -/
theorem delivery_limits {b : ℕ} {s P E C : ℝ}
    (hk : 0 < k₀) (hK : k₀ < K₀) (hs : 0 < s)
    (hsb : (b:ℝ)/2 ≤ s) (hs' : s ≤ 5/2) (hb : 0 < b)
    (prior : SpectralPriors S b s P E C)
    (r : RadialBlocks S F) (H : PhysicalBranches S F k₀) :
    (∃ D : ℝ, 0 < D ∧ ∀ a ∈ S, ∀ z ∈ S, BddAbove (mismatch F a z '' Ici k₀) →
      energyError a z ≤ D * maximum (mismatch F a z) (Ici k₀)) ∧
    (∃ D : ℝ, 0 < D ∧ ∀ a ∈ S, ∀ z ∈ S, BddAbove (mismatch F a z '' Ici k₀) →
      uniformError a z ≤ D * maximum (mismatch F a z) (Ici k₀) ^
        ((b : ℝ) / ((b : ℝ) + 1))) ∧
    (∀ K κ : ℝ, validWindow k₀ K₀ (1/2) K κ →
      ∀ a ∈ S, ∀ z ∈ S, (∀ k ∈ Icc κ K, F a k = F z k) → a.n = z.n) := by
  have hi := uniform_from_propositions hk hK hs.le prior r (physical_windows hk H)
  obtain ⟨_, _, bound⟩ := spectral_uniform hk hK hsb hs' hi
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨all_frequencies bound hs,
    all_frequencies_uniform bound (by positivity) (by positivity), ?_⟩
  intro K κ hw a ha z hz he
  exact window_unique bound ((hk.trans hK).trans_le hw.1) hs hw ha hz he

end Helmholtz.Continuation.Original.Sobolev
end
