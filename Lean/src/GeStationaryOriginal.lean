import GeStationaryCover

/-!
Lemma 5.7, lines 1848–1913. Classification C.
First select the partition and the common C³ and C¹ amplitude
budget T. Then insert the previous lemma at this T, taking its C
before the final constant D. Neither cutoff functions nor an
operator comparison for the data are assumed by the caller.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {S : Set Medium} {b : ℝ} {u : Rays} {τ : ExitTimes}
  {J : Medium → Contrast → InData b}

theorem raise_budget {F : Optics} {R A B : ℝ} (h : F.Regular R A)
    (ha : A ≤ B) : F.Regular R B := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨h₀.trans ha,h₁,h₂,h₃,h₄,?_⟩
  intro x hx
  obtain ⟨h₆,h₇,h₈⟩ := h₅ x hx
  exact ⟨h₆.mono ha,h₇.mono ha,h₈.mono ha⟩

/-- Paper, Lemma 5.7. Both estimates use the same physical P_c and
the same incoming measure and Jacobi determinant as in Lemma 5.5. -/
theorem stationary_original {R A c δ : ℝ} (hr : 1 < R) (hb : R < b)
    (hc : 0 < c) (hd : 0 < δ) (hin : RayInput S b u τ J) :
    ∃ T : ℝ, 0 < T ∧ ∀ C : ℝ, 0 ≤ C →
    ∃ D : ℝ, 0 < D ∧ ∀ n ∈ S, ∀ (Q : Entry) (P : Center),
      PullbackNull b Q → Through n τ Q P → Santalo n b u τ Q → EntranceLaw n b u →
      ∀ F : Optics, F.Regular R A → PeriodicOptics F R (arclength b) →
      Geometry F R c → PolarLaw n u τ Q P (spreading F) → Oriented F n b u τ Q P →
      ∀ k : ℝ, 1 ≤ k →
      FinitePhase F (patch (arclength b) δ) R (arclength b) k T C →
      ∀ v : Contrast, Supported v →
      let Z₀ := observed F R (arclength b) k v
      negativeHalf v ≤ D*(Z₀+k^(-(1/2:ℝ))*‖v‖) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂(volume : Measure Plane), |v x| ≤ M) →
        ∀ g : Scalar, Continuous g → HasCompactSupport g →
          |Stationary.pairing (interior R) (normalKernel F) g v| ≤
            D*Z₀*Real.sqrt (riesz R g)+D*k⁻¹*M*(∫ x, |g x|) := by
  have hp := zero_lt_one.trans (hr.trans hb)
  have hL : 0 < arclength b := by unfold arclength; positivity
  obtain ⟨T,χ,B,hB,hχ⟩ := arc_cover hL hd
  let Ω := fun i : T ↦ patch (arclength b) δ i.val
  have hh : ArcCover χ Ω (arclength b) (max A B) := by
    refine ⟨hχ.1,?_⟩
    intro i
    exact ⟨(hχ.2 i).1.mono (le_max_right _ _),(hχ.2 i).2⟩
  refine ⟨ampCost (max A B),ampCost_pos (hB.trans (le_max_right _ _)),?_⟩
  intro C hC
  obtain ⟨D,hD,hf⟩ := stationary (A := max A B) T hr hb hc hC hin
  refine ⟨D,hD,?_⟩
  intro n hn Q P hq hp' hs he F h hw hg hl ho k hk h₅
  exact hf n hn Q P hq hp' hs he F (raise_budget h (le_max_left _ _))
    hw hg hl ho χ Ω hh k hk (fun q hq' hphase i ↦ h₅ q hq' hphase i.val)

#print axioms raise_budget
#print axioms stationary_original
end Helmholtz.Paper.Stationary.Polar
end
