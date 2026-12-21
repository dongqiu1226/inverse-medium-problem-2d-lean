import ScMeshExclusion

/-!
Lemma 4.2, lines 855–879. Application to a rejected pair,
including the support margins, the principal sign and the
power after taking the square root. The one-factor symbolic
rules in the statement still require the semiclassical calculus.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {d ε T s D K h M : ℝ} {N : ℕ}

def tubeSymbol (a : ℝ → ℝ) (N : ℕ) (d ε T : ℝ) (b v : V) (j : ℕ) :=
  moving a (layer N j d) ε T b v

theorem tube_region (hd : d ∈ Ioc (0:ℝ) 1) (he : ε ∈ Icc (0:ℝ) 1)
    (ht : T ≤ d) (hs : s ∈ Icc 0 T)
    {j : ℕ} (hj : j ≤ N) {b v z : V} (hv : ‖v‖ ≤ D)
    (hz : ‖tubeOffset b v T s z‖ ≤ tubeRadius (layer N j d) ε T s) :
    ‖z-b‖ ≤ (7+D)*d := by
  have hu := hz.trans (radius_upper he.1 hs.1 ht _)
  have hd' := hd.1
  have hD := (norm_nonneg _).trans hv
  have hr : ‖(s-T) • v‖ ≤ d*D := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hs.2)]
    exact mul_le_mul (by linarith [hs.1]) hv (norm_nonneg _) hd'.le
  have hb := norm_le_norm_sub_add (z-b) ((s-T) • v)
  unfold tubeOffset at hu
  nlinarith [layer_upper hd.1 hj,hd.2,he.2]

def pairCost (K T : ℝ) (N : ℕ) := K*(ladderCost K T N + 1) + K^2

theorem pair_cost_mono (hk : 1 ≤ K) (ht : 0 ≤ T) (hu : T ≤ d) (N : ℕ) :
    pairCost K T N ≤ pairCost K d N := by
  have hK : 0 < K := by linarith
  unfold pairCost ladderCost expense
  gcongr

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {Λ σ : ℝ} {U : ℝ → Op}
variable {G : Graph} {Q I B : Op}

theorem rejected_pair (hp : PositiveSA G)
    (rep : ∀ x y, G x y ↔ spectralGraph Φ E x y)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (hh : 0 < h) (hu : h ≤ 1) (hk : 1 ≤ K)
    (hm : 0 ≤ M) (hN : 80*M ≤ (N:ℝ))
    (hd : d ∈ Ioc (0:ℝ) 1) (he : ε ∈ Icc (0:ℝ) 1) (ht : T ∈ Icc 0 d)
    (b v z : V) (hv : ‖v‖ ≤ D)
    (reject : discardDist d ε < ‖z - b + T • v‖)
    {a : ℝ → ℝ} (ha : TubeCutoff (transitionWidth N d ε) a)
    (Yh : V → V) (near : ∀ w, ‖w-b‖ ≤ (7+D)*d → ‖Yh w-v‖ ≤ ε)
    (quant : (V → ℝ) → Op) (neg : ∀ q, quant (-q) = -quant q)
    (eligible : (V → ℝ) → Prop) (garding : SharpLower eligible quant K (micro h))
    (q : ℕ → ℝ → V → ℝ) (hq : q = tubeSymbol a N d ε T b v)
    (A : ℕ → ℝ → Op) (haq : ∀ j t, A j t = quant (q j t))
    (hI : ‖I‖ ≤ K) (hB : ‖B‖ ≤ K)
    (band : ∀ u : Signal, InBand Φ E Λ (I u))
    (layers : ∀ j ≤ N, ∀ s ∈ Icc 0 T, ‖A j s‖ ≤ K)
    (initial : ∀ j < N, (∀ u w, ‖u-z‖ ≤ d^2 → q j 0 w ≠ 0 → d^2 < ‖u-w‖) →
      ‖(A j 0).comp I‖ ≤ K*micro h^N)
    (final : (∀ u, ‖u-b‖ ≤ d^2 → q 0 T u = 1) →
      ‖B - B.comp (A 0 T)‖ ≤ K * micro h^N)
    (rules : ∀ j < N, ∀ s ∈ Icc 0 T,
      (∀ w ∈ tsupport (q j s), ∀ᶠ u in 𝓝 w, q (j+1) s u = 1) →
      eligible (-(transport Yh (q j) s)) ∧
      ∃ J C L : Op,
        HasDerivAt (fun t ↦ (A j t).restrictScalars ℝ) (J.restrictScalars ℝ) s ∧
        CommutesOnGraph G σ h (A j s) C ∧ ‖J+C‖ ≤ K ∧
        ‖A j s - (A j s).comp (A (j+1) s)‖ ≤ K*micro h^N ∧
        ‖J+C - (J+C).comp (A (j+1) s)‖ ≤ K*micro h^N ∧
        ‖J+C-L‖ ≤ K*micro h ∧
        ‖normProduction (quant (q j s)) L - quant (transport Yh (q j) s)‖ ≤ K*micro h) :
    ‖B.comp ((U T).comp I)‖ ≤ pairCost K d N * h^M := by
  have hstart (j : ℕ) (hj : j < N) : ‖(A j 0).comp I‖ ≤ K*micro h^N := by
    apply initial j hj
    rw [hq]
    exact fun u w hu hw ↦ discarded_separation hd.1 he.1 ht.1 ht.2 ha b v z
      reject u w hu hj.le hw
  have hend : ‖B - B.comp (A 0 T)‖ ≤ K * micro h^N := by
    apply final
    rw [hq]
    exact fun u hu ↦ target_plateau hd.1 he.1 ha b v u hu T 0
  refine (target_norm ev hh hu hk ht.1 hm hN hI hB hend ?_).trans
    (mul_le_mul_of_nonneg_right (pair_cost_mono hk ht.1 ht.2 _) (by positivity))
  intro u
  refine layer_cost hp rep ev clip hΛ hh hu hk ht.1 hI band layers hstart ?_ u
  intro j hj s hs
  have hmarg : ∀ w ∈ tsupport (q j s), ∀ᶠ p in 𝓝 w, q (j+1) s p = 1 := by
    rw [hq]
    exact fun w hw ↦ nested_neighborhood hd.1 he.1 ht.2 hs hj ha b v w hw
  obtain ⟨hel,J,C,L,hJ,hC,hb,hl,hl',hc,hp'⟩ := rules j hj s hs hmarg
  rw [← haq] at hp'
  refine ⟨J,C,L,quant (transport Yh (q j) s),hJ,hC,hb,hl,hl',hc,hp',?_⟩
  apply sharp_upper garding hel (neg _)
  rw [hq]
  exact cutoff_transport ha (transition_choice hd.1 he.1 N).2.1
    (layer_positive hd.1 N j) he.1 hs.2 b v Yh
    (fun w hw ↦ near _ (tube_region hd he ht.2 hs hj.le hv hw))

#print axioms tube_region
#print axioms pair_cost_mono
#print axioms rejected_pair

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
