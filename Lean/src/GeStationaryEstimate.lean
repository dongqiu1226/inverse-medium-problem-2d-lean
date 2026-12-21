import GeStationaryWeighted

/-!
Lemma 5.7, lines 1850–1861. Classification C.
Uniform closure using the previous Lemma 5.5 and the previous
Lemma 5.6 as the respective ray and arc estimates. No quadratic
bound on the desired kernel is supplied.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

theorem restore_half {B D k X Y Z₀ H : ℝ} (hb : 0 < B) (hd : 0 < D)
    (hk : 0 < k) (hx : 0 ≤ X) (hz : 0 ≤ Z₀) (hH : H ≤ B*Y)
    (hy : Y^2 ≤ D*(Z₀^2+k⁻¹*X^2)) :
    H ≤ (D+B*Real.sqrt D)*(Z₀+k^(-(1/2:ℝ))*X) := by
  have ht : k^(-(1/2:ℝ)) = (Real.sqrt k)⁻¹ := by
    rw [Real.rpow_neg hk.le,Real.sqrt_eq_rpow]
  rw [ht]
  let Y₀ := Z₀+(Real.sqrt k)⁻¹*X
  have hp : 0 ≤ Y₀ := by unfold Y₀; positivity
  have hh : Z₀^2+k⁻¹*X^2 ≤ Y₀^2 := by
    unfold Y₀
    rw [add_sq,mul_pow,inv_pow,Real.sq_sqrt hk.le]
    linarith [show 0 ≤ 2*Z₀*((Real.sqrt k)⁻¹*X) by positivity]
  have hu : Y ≤ Real.sqrt D*Y₀ := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg D) hp)
    rw [mul_pow,Real.sq_sqrt hd.le]
    exact hy.trans (mul_le_mul_of_nonneg_left hh hd.le)
  refine hH.trans ((mul_le_mul_of_nonneg_left hu hb.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hd.le) hp

def arclength (b : ℝ) := 2*π*b

variable {S : Set Medium} {b : ℝ} {u : Rays} {τ : ExitTimes}
  {J : Medium → Contrast → InData b}

/-- Original inequalities of Lemma 5.7. The constant is chosen before
the medium, the ray chart, the optical probe and the frequency. -/
theorem stationary (ι : Type) [Fintype ι]
    {R A c C : ℝ} (hr : 1 < R) (_hb : R < b) (hc : 0 < c) (hC : 0 ≤ C)
    (hin : RayInput S b u τ J) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ∈ S, ∀ (Q : Entry) (P : Center),
      PullbackNull b Q → Through n τ Q P → Santalo n b u τ Q → EntranceLaw n b u →
      ∀ F : Optics, F.Regular R A → PeriodicOptics F R (arclength b) →
      Geometry F R c → PolarLaw n u τ Q P (spreading F) → Oriented F n b u τ Q P →
      ∀ (χ : Cuts ι) (Ω : ι → Set ℝ), ArcCover χ Ω (arclength b) A →
      ∀ k : ℝ, 1 ≤ k → FinitePhase F Ω R (arclength b) k (ampCost A) C →
      ∀ v : Contrast, Supported v →
      let Z₀ := observed F R (arclength b) k v
      negativeHalf v ≤ D*(Z₀+k^(-(1/2:ℝ))*‖v‖) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂(volume : Measure Plane), |v x| ≤ M) →
        ∀ g : Scalar, Continuous g → HasCompactSupport g →
          |Stationary.pairing (interior R) (normalKernel F) g v| ≤
            D*Z₀*Real.sqrt (riesz R g)+D*k⁻¹*M*(∫ x, |g x|) := by
  obtain ⟨_,_,hrep,B,hB,hbound⟩ := hin
  obtain ⟨D,hD,hd⟩ := stationary_comparison ι (A := A) (L := arclength b) hr hc hC
  refine ⟨D+B*Real.sqrt D,by positivity,?_⟩
  intro n hn Q P hq hp hs he F h hw hg hl ho χ Ω hχ k hk hf v hv
  obtain ⟨hi,hu,ht⟩ := hd k hk F χ Ω h hw hχ hg hf v
  have hh := weighted_lower hr hg hn hrep hq hp hs hl he ho hv hi
  have hz := observed_nonneg F R (arclength b) k v
  have hk' := zero_lt_one.trans_le hk
  refine ⟨restore_half hB hD hk' (norm_nonneg _) hz (hbound n hn v hv) (hh.trans hu),?_⟩
  intro M hM hLimit g ht' hsup
  have ha : D ≤ D+B*Real.sqrt D := le_add_of_nonneg_right (by positivity)
  have hi' : 0 ≤ ∫ x, |g x| := integral_nonneg (fun _ ↦ abs_nonneg _)
  apply (ht M hM hLimit g ht' hsup).trans
  gcongr

#print axioms restore_half
#print axioms stationary
end Helmholtz.Paper.Stationary.Polar
end
