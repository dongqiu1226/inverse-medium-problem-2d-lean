import HourDQuantize
import Helmholtz.P1S4WaveCFC

/-!
Application of the exterior estimate to the actual CFC evolution.
The microlocal cutoff is on the output. Multiplication by √m is the
identity on the main packet and is applied to the weighted error
only. All constants are independent of the smoothing parameter,
the medium and the energy in the fixed band.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (coneSymbol conePacket HankelProfile)
open Helmholtz.Paper.WKB (DivergenceRule)
open Helmholtz.Radial (Profile)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Quantize (Quantized)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball)

variable {H : Profile} {F : ℝ → ℂ} {ψ : Symbol} {m : ℝ → Plane → ℝ}
  {U : ℝ → Op} {W Q B : Op} {χ «ω» : ℝ → ℝ}
  {h a b d r R T M L C D S N J E : ℝ} {u : Plane × Plane → ℂ}

/-- A statement purely about propagation, without Hankel functions,
a time integral, or a limiting resolvent. -/
def terminalEstimate (m : ℝ → Plane → ℝ) (χ «ω» : ℝ → ℝ)
    (h T S D q : ℝ) (B W : Op) : Prop :=
  ∀ t ∈ Ioc 0 T, deriv «ω» t ≠ 0 → ∀ g : Signal, (∀ᵐ y : Plane, y ∉ ball S → g y = 0) →
    ∃ v : Signal, ‖v‖ ≤ D*h^q*‖g‖ ∧
      (ContinuousLinearMap.id ℂ Signal - B) ((Helmholtz.P1S4Resolvent.operator m χ h t) g) = W v

theorem root_packet (he : Eligible d (m h)) (hr : 3/2 < r) (hu : coneSymbol r R 1 u)
    (w : Weights (m h)) (α : Plane → ℂ) (x : Plane) :
    (Real.sqrt (m h x):ℂ)*superpose u h α x = superpose u h α x := by
  by_cases hx : r < ‖x‖
  · simp [he.2.2 x (hr.trans hx)]
  have hz (η : Plane) : u (x,η) = 0 := by
    by_contra hn
    exact hx (hu.2 (x,η) (subset_closure hn)).2.1
  simp [superpose,conePacket,hz]

def terminalCost (T M C D J : ℝ) := C*(T*M*(J*J)) + J*(T*M*(D*J))

theorem terminal_packets (hh : 0 < h) (he : Eligible d (m h))
    (hr : 3/2 < r) (hu : coneSymbol r R 1 u) (hw : spatial (decayWeight L) W)
    (w : Weights (m h)) (hJ : 0 ≤ J) (hj : ‖w.B‖ ≤ J) (hj' : ‖w.T‖ ≤ J)
    (ht : 0 ≤ T) (hM : 0 ≤ M) (hm : ∀ t ∈ Ioc 0 T, |deriv «ω» t| ≤ M)
    (ho : Continuous (deriv «ω»)) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hc : ∀ g, Continuous (fun t => U t (Q g)))
    (hp : ∀ t, ‖(U t).comp Q‖ ≤ J)
    (hop : ∀ t, (U t).comp Q = Helmholtz.P1S4Resolvent.operator m χ h t)
    (hb : packetCut u h C B) (hl : terminalEstimate m χ «ω» h T S D (N+5/2) B W)
    (f : Signal) (hf : ∀ᵐ y : Plane, y ∉ ball S → f y = 0) :
    coneSplit u L h (terminalCost T M C D J) N f (remainderSource w U Q «ω» h E T f) := by
  let g := w.B f
  let z := cutoffSource U h E T «ω» (Q g)
  let A := ContinuousLinearMap.id ℂ Signal - B
  have hg : ‖g‖ ≤ J*‖f‖ :=
    (w.B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
  have hg' : ∀ᵐ y : Plane, y ∉ ball S → g y = 0 := by
    filter_upwards [w.inverse f,hf] with y hy hy' hs
    simp [g,hy,hy' hs]
  have hz : ‖z‖ ≤ T*M*(J*J*‖f‖) := by
    apply terminal_source_bound ht hM (by positivity) hm
    intro t _ _
    exact (((U t).comp Q).le_opNorm g).trans ((mul_le_mul (hp _) hg (norm_nonneg _) hJ).trans_eq
      (by ring))
  obtain ⟨α,hi,ha,hα,heq⟩ := hb z
  have hres (t : ℝ) (ht : t ∈ Ioc 0 T) (hω : deriv «ω» t ≠ 0) :
      ∃ v, ‖v‖ ≤ D*h^(N+5/2)*(J*‖f‖) ∧ A (U t (Q g)) = W v := by
    obtain ⟨v,hv,he⟩ := hl t ht hω g hg'
    rw [← hop] at he
    exact ⟨v,hv.trans (mul_le_mul_of_nonneg_left hg (by positivity)),he⟩
  obtain ⟨v,hv,hev⟩ := terminal_weighted (E := E) (h := h) hw ht hM
    (by positivity : 0 ≤ D*h^(N+5/2)*(J*‖f‖)) hm ho (hc g) hres
  refine ⟨α,w.T v,hi,ha,?_,?_,?_⟩
  · refine hα.trans ((mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ C*h⁻¹)).trans ?_)
    calc
      _ = C*(T*M*(J*J))*h⁻¹*‖f‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ J*(T*M*(D*J)))) (by positivity))
        (norm_nonneg _)
  · refine (w.T.le_opNorm _).trans ((mul_le_mul hj' hv (norm_nonneg _) hJ).trans ?_)
    calc
      _ = J*(T*M*(D*J))*h^(N+5/2)*‖f‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : 0 ≤ C*(T*M*(J*J)))) (by positivity))
        (norm_nonneg _)
  · have hsplit : z = B z + W v := by
      change z - B z = W v at hev
      exact (sub_eq_iff_eq_add'.mp hev)
    have hrep : remainderSource w U Q «ω» h E T f = w.T (B z) + W (w.T v) := by
      change w.T z = _
      exact (congrArg w.T hsplit).trans (by rw [map_add,commutes_spatial w.root hw])
    filter_upwards [Lp.coeFn_add (w.T (B z)) (W (w.T v)),w.root (B z),hw (w.T v),heq]
      with y h₁ h₂ h₃ h₄
    rw [hrep,h₁,Pi.add_apply,h₂,h₃,h₄,root_packet he hr hu w]

theorem exterior_return (c : ClassicalFacts H) (hd : DivergenceRule)
    (hf : HankelProfile 1 (H 0) F) (hu : coneSymbol r R 1 (coneLift ψ))
    (hs : 3/2 < S) (hr : S < r) (hR : 0 < R) (hL : 1/2 < L)
    (ha : 0 < a) (b : ℝ) (ht : 0 ≤ T) (ho : ContDiff ℝ 1 «ω»)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (hn : 0 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ (m : ℝ → Plane → ℝ)
      (d : ℝ), Eligible d (m h) → ∀ (χ : ℝ → ℝ) (U : ℝ → Op) (Q B W : Op)
      (w : Weights (m h)), ‖w.B‖ ≤ J → ‖w.T‖ ≤ J →
      (∀ g, Continuous (fun t => U t (Q g))) → (∀ t, ‖(U t).comp Q‖ ≤ J) →
      (∀ t, (U t).comp Q = Helmholtz.P1S4Resolvent.operator m χ h t) →
      Quantized ψ h (fun _ => 1) B → spatial (decayWeight L) W →
      terminalEstimate m χ «ω» h T S D (N+5/2) B W →
      freeReturn H w U Q «ω» a b h T S (K*h^N) := by
  have hdω := ho.continuous_deriv (by norm_num)
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc 0 T)).exists_bound_of_continuousOn
    hdω.continuousOn
  have hM' := (norm_nonneg _).trans (hM 0 ⟨le_rfl,ht⟩)
  obtain ⟨C,hC,hB⟩ := quantized_packets hu hR
  obtain ⟨K,hk,h⟩ := return_from_cone c hd hf hu (by linarith : 0 ≤ S) hr hR hL ha b
    (by unfold terminalCost; positivity : 0 ≤ terminalCost T M C D J) hn
  refine ⟨K,hk,?_⟩
  intro s hh m d he χ U Q B W w hj hj' hc hp hop hb hw hl
  apply h _ hh w U Q «ω» T
  intro E _ f hF
  exact terminal_packets hh.1 he (hs.trans hr) hu hw w hJ hj hj' ht hM'
    (fun t ht => hM t (Ioc_subset_Icc_self ht)) hdω hD hC hc hp hop (hB _ hh.1 _ hb) hl f hF

#print axioms root_packet
#print axioms terminal_packets
#print axioms exterior_return
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
