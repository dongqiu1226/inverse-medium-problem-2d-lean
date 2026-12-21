import Helmholtz.P1S6EmissionPower
import Helmholtz.P1S6EmissionEstimate

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform rapid free composition for the original incoming operator, including fixed medium frequency N as the semiclassical parameter tends to zero. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A F : Waves μ →L[ℂ] Waves μ} {T : Kernel Ω} {B : Ω → Ω → ℂ}

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model
open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : Ω → E} {t : ℝ} {χ : ContDiffBump (0:E)}
  {K : Mask E} {a : E × E → ℝ} {H g : E → ℂ} {κ : C(Ω,ℂ)}

open Hankel
open scoped ContDiff

variable [SecondCountableTopology Ω]
  (M : Model E) (lee : LeeFlow (Phase E)) (e : OrthonormalBasis (Fin 2) ℝ E)
  {B₀ : ℂ → ℂ} (W : Op E (Waves μ →L[ℂ] Waves μ))

def WeylTest (p : Ω → E) (K : Mask E) (W : Op E (Waves μ →L[ℂ] Waves μ)) :=
  ∀ t : ℝ, 0 < t → ∀ a : Slice E, ContDiff ℝ ∞ a → HasCompactSupport a →
    Represents μ (realOp W t (K t a)) (fun x y => weylKernel t (K t a) (p x) (p y))

set_option maxHeartbeats 900000 in
theorem free_decay (bg : M.Background) (hd : DenseRange (embed μ))
    (hp : Topology.IsClosedEmbedding p)
    (hm : Measure.map p μ = volume.restrict (Metric.closedBall (0:E) 4))
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest p K W) (hB : Outgoing B₀) (r d : ℕ) :
    ∃ A D : ℝ, 1 ≤ A ∧ 0 < D ∧ ∃ L : ℕ, ∀ x : Regime, A ≤ x.N → x.h ≤ 1 →
      ∀ (F cut : Waves μ →L[ℂ] Waves μ) (κ : C(Ω,ℂ)), supported p κ →
        (∀ f : C(Ω,ℂ), cut (embed μ f) = embed μ (κ*f)) →
        Integrable (Function.uncurry (scaledFree p x.h (Hankel.free B₀ x.h))) (μ.prod μ) →
        Represents μ F (scaledFree p x.h (Hankel.free B₀ x.h)) →
        ‖M.incomingAt lee e (cutOp K W) r x x.b ∘L (F ∘L cut)‖ ≤ D*x.h^d*x.N^L ∧
        ‖(M.incomingAt lee e (cutOp K W) r x x.b)† ∘L (F ∘L cut)‖ ≤ D*x.h^d*x.N^L := by
  obtain ⟨A,C,hA,hC,L,h⟩ := M.incoming_packets lee e bg hB (shield_cont χ)
    (shield_compact χ hr) (shield_radius χ hr) r d
  have hu : 0 ≤ cost μ := by unfold cost normCost;positivity
  refine ⟨A,(1+cost μ)*C,hA,by positivity,L,?_⟩
  intro x hN ht F cut κ hκ hq hi hF
  obtain ⟨hs,hx⟩ := h x hN ht
  have hc := ((M.incoming_normalized lee e r (fun _ => x) (fun _ => ht)).1 0)
  have ha : ContDiff ℝ ∞ (M.incomingReal lee e r x) := by simpa using hc
  have hg := (hB.uniform (E:=E) (t:=fun _ => x.h) (fun _ => x.hp) (fun _ => ht)).1 0
  have hpr := hw x.h x.hp _ ha hs.compact
  have hv := mul_nonneg (mul_nonneg hC.le (pow_pos x.hp d).le)
    (pow_pos (zero_lt_one.trans_le x.hn) L).le
  obtain ⟨he,hb⟩ := op_bound hv hd hp hm hκ hq hs ha.continuous x.hp hk hr
    hg.continuous (exact_away B₀ x.h) hi hF hpr hx
  rw [M.incoming_real,real_cut,he]
  have h₁ := hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hv)
  simp only [← mul_assoc] at h₁
  exact ⟨h₁,h₁⟩

#print axioms WeylTest
#print axioms free_decay
end Helmholtz.Instability.P1HS

