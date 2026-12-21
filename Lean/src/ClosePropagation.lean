import PaperA
import ScMovingCommutator
import ScRejectedPair

/-! main.tex 825–879. Reject one pair of actual cutoffs. Select all
commutator constants before the frequency, medium, direction or elapsed
time is chosen. The separation estimates on raw products and the ordinary
symbolic product and sharp lower bound are still required. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph

/-- Pay for the generator on a separated product by expanding forty
extra orders in the dilated calculus. -/
theorem separated_generator {h K : ℝ} {N : ℕ} (hh : 0 < h) (hu : h ≤ 1)
    (hk : 0 ≤ K) {X : Op} (hx : h*‖X‖ ≤ K * micro h ^ (40+N)) :
    ‖X‖ ≤ K * micro h ^ N := by
  have he : Helmholtz.P1S4Moving.gap h = micro h := by
    unfold Helmholtz.P1S4Moving.gap micro
    norm_num
  have hs := Helmholtz.WFA1.paper_remainder hh hu N (40+N) le_rfl
  rw [he] at hs
  calc
    ‖X‖ = h⁻¹ * (h * ‖X‖) := (inv_mul_cancel_left₀ hh.ne' _).symm
    _ ≤ h⁻¹ * (K * micro h ^ (40+N)) :=
      mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hh.le)
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hs hk

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {d ε D α : ℝ} {N : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {Λ : ℝ} {U : ℝ → Op}
variable {Q I B : Op}

theorem physical_rejection (api : FreeTestCalculus) (hα : 0 < α)
    (C : ℝ) (J₂ : Plane → List Plane → ℝ) (L : Phase ≃L[ℝ] V)
    (hd : d ∈ Ioc (0:ℝ) 1) (he : ε ∈ Icc (0:ℝ) 1)
    (b v : V) (hv : ‖v‖ ≤ D)
    {a : ℝ → ℝ} (ha : TubeCutoff (transitionWidth N d ε) a) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ K h T σ M : ℝ, K₀ ≤ K → 0 < h → h ≤ 1 → phaseScale h ≤ 1 →
    T ∈ Icc 0 d → |σ| = 1 → 0 ≤ M → 80*M ≤ (N:ℝ) →
    ∀ m : Plane → ℝ, ContDiff ℝ ∞ m → FirstBound m C → (∀ x, α ≤ m x) →
    (∀ e es x, |along (step m e) es x| ≤ J₂ e es * h ^ (-(39/40:ℝ)*(es.length:ℝ))) →
    ∀ p : Weights m, PositiveSA (operator p h) →
    (∀ x y, operator p h x y ↔ spectralGraph Φ E x y) →
    (∀ t, Mult Φ (phase E (σ*t) h) (U t)) →
    Mult Φ (clipped E Λ) Q → 0 ≤ Λ →
    ∀ z : V, discardDist d ε < ‖z - b + T • v‖ →
    ∀ Yh : V → V, (∀ w, ‖w-b‖ ≤ (7+D)*d → ‖Yh w-v‖ ≤ ε) →
    ∀ quant : (V → ℝ) → Op, (∀ q, quant (-q) = -quant q) →
    ∀ eligible : (V → ℝ) → Prop, SharpLower eligible quant K (micro h) →
    let q := tubeSymbol a N d ε T b v
    let A := fun j t ↦ quant (q j t)
    ‖I‖ ≤ K → ‖B‖ ≤ K → (∀ u : Signal, InBand Φ E Λ (I u)) →
    (∀ j ≤ N, ∀ s ∈ Icc 0 T, ‖A j s‖ ≤ K) →
    (∀ j < N, (∀ u w, ‖u-z‖ ≤ d^2 → q j 0 w ≠ 0 → d^2 < ‖u-w‖) →
      ‖(A j 0).comp I‖ ≤ K*micro h^N) →
    ((∀ u, ‖u-b‖ ≤ d^2 → q 0 T u = 1) → ‖B - B.comp (A 0 T)‖ ≤ K * micro h^N) →
    (∀ j < N, ∀ s ∈ Icc 0 T,
      (∀ w ∈ tsupport (q j s), ∀ᶠ u in 𝓝 w, q (j+1) s u = 1) →
      let f := fun x ↦ q j s (embedPhase L x)
      eligible (-(transport Yh (q j) s)) ∧
      kernelAction (A j s) (leftPhase h f) ∧
      ‖A j s - (A j s).comp (A (j+1) s)‖ ≤ K*micro h^N ∧
      ∃ J R : Op,
        HasDerivAt (fun t ↦ (A j t).restrictScalars ℝ) (J.restrictScalars ℝ) s ∧
        kernelAction R (leftPhase h (hamiltonAction m f)) ∧
        ‖J+(σ:ℂ) • R‖ ≤ K/2 ∧
        ‖normProduction (A j s) (J+(σ:ℂ) • R) -
          quant (transport Yh (q j) s)‖ ≤ K*micro h ∧
        ∀ X : Op, kernelAction X
          (commKernel h (principalCoeff m) (conjugatePotential m) f) →
          let W := J+(σ:ℂ) • X
          h * ‖W - W.comp (A (j+1) s)‖ ≤ K*micro h^(40+N)) →
    ‖B.comp ((U T).comp I)‖ ≤ pairCost K d N * h^M := by
  classical
  choose D₀ hD₀ moment using fun i : Fin (N+1) ↦ tube_moments L b v hd.1 he N i.val ha
  choose c hc bound using fun i ↦ commutator_825 api hα (hD₀ i) C J₂
  have hn : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ ↦ (hc i).le
  refine ⟨1 + 2 * ∑ i, c i, by linarith, ?_⟩
  intro K h T σ M hk hh hu hs ht hσ hm hN m hsm hf hp hj p hsa rep ev clip hΛ
  intro z reject Yh near quant neg eligible lower
  intro q A hI hB band layers initial final rules
  have hK : 1 ≤ K := by linarith
  have hK' := zero_le_one.trans hK
  refine rejected_pair hsa rep ev clip hΛ hh hu hK hm hN hd he ht b v z hv reject ha
    Yh near quant neg eligible lower q rfl A (fun _ _ => rfl) hI hB band layers initial final ?_
  intro j hj' s htime margin
  obtain ⟨hel,hA,hcut,J,R,hJ,hR,hmain,hprod,sep⟩ := rules j hj' s htime margin
  let i : Fin (N+1) := ⟨j, by omega⟩
  obtain ⟨reg,budget⟩ := moment i T s ht.2 htime
  obtain ⟨X,hX,hgraph⟩ := bound i h hh hu hs m hsm hf hp hj p _ reg budget (A j s) R hA hR
  obtain ⟨hcomm,herr⟩ := hgraph σ hσ
  have hc' : c i ≤ K/2 := by
    have := Finset.single_le_sum (f := c) (fun k _ => (hc k).le) (Finset.mem_univ i)
    linarith
  have hμ : micro h ≤ 1 := Real.rpow_le_one hh.le hu (by norm_num : (0:ℝ) ≤ 1/40)
  have small : ‖J + (σ:ℂ) • X - (J + (σ:ℂ) • R)‖ ≤ c i * micro h := by
    rw [add_sub_add_left_eq_sub]
    exact herr
  refine ⟨hel,J,(σ:ℂ) • X,J+(σ:ℂ) • R,hJ,hcomm,?_,hcut,
    separated_generator hh hu hK' (sep X hX),?_,hprod⟩
  · have hs' := small.trans (mul_le_of_le_one_right (hc i).le hμ)
    exact (norm_le_norm_sub_add (J+(σ:ℂ) • X) (J+(σ:ℂ) • R)).trans (by linarith)
  · exact small.trans (mul_le_mul_of_nonneg_right (by linarith) (by unfold micro; positivity))

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
