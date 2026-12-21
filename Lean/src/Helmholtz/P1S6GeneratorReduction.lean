import Helmholtz.P1S6FieldResolvent

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform k^(3/2) N^L reduction on 1 ≤ k < ∞. If k ≤ N only the ordinary resolvent is used. Otherwise the high-frequency transfer applies with no k ≤ N^J restriction. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
open Complex Difference

open GeneratorScales Original
variable (e : OrthonormalBasis (Fin 2) ℝ E) (A : Op E (Act V)) (P D : CompOp E (Act V))
  (pair : V →L[ℝ] V →L[ℝ] H)

theorem generator_reduction (bg : M.Background)
    (hl : LeftEstimate e A P) (hr : RightEstimate e A D) (hz : ZeroEstimate A)
    {C D₀ : ℝ} (hc : 1 ≤ C) (hd : 0 < D₀) (m L : ℕ) :
    ∃ S K : ℝ, 1 ≤ S ∧ 0 < K ∧ ∃ Z : ℕ, ∀ x : Regime, S ≤ x.N → x.h ≤ 1 →
    ∀ (f : ℝ → H) (G : ℝ → Action V) (Q L₀ : Action V) (U : V)
      (free cut : Act V) (Y : ℝ → Act V) (O : Set ℝ),
    IsOpen O → (∀ u, |u| ≤ (x.N^3)⁻¹ → u ∈ O) →
    (∀ u w, ‖pair u w‖ ≤ ‖u‖ * ‖w‖) →
    (∀ t ∈ O, ∀ s ∈ O, ∀ v, G s v - G t v = (s-t) • G t (Q (G s v))) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖G u‖ ≤ C*x.h⁻¹) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖L₀ + u • Q‖ ≤ C) →
    ‖Q‖ ≤ C → ‖U‖ ≤ C →
    (∀ u ∈ O, f u = x.h⁻¹^2 • pair (total G Q L₀ U u) (Q (total G Q L₀ U u))) →
    (x.N < x.h⁻¹ →
      (∀ v, Q v = M.signal A x v) ∧
      (∀ w, ‖pair U w‖ ≤ C*x.h⁻¹^(-(1/2:ℝ))*‖w‖) ∧
      (∀ u, |u| ≤ (x.N^3)⁻¹ → ∀ v, G u v = free (v + (L₀ + u • Q) (G u v))) ∧
      (∀ u, |u| ≤ (x.N^3)⁻¹ → ∀ v, cut ((L₀ + u • Q) v) = (L₀ + u • Q) v) ∧
      (∀ u, ∀ hu : |u| ≤ (x.N^3)⁻¹, M.OnShell lee e A P D pair
        (atParam x u hu) (depth m) (total G Q L₀ U u)) ∧
      (∀ u, |u| ≤ (x.N^3)⁻¹ → ∀ a d, pair a (M.incomingAt lee e A (depth m) x u d) =
        pair (Y u a) d) ∧
      (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖(M.incomingAt lee e A (depth m) x u).comp (free.comp cut)‖ ≤
        D₀*x.h^(depth m)*x.N^L ∧ ‖(Y u).comp (free.comp cut)‖ ≤ D₀*x.h^(depth m)*x.N^L)) →
    ‖iteratedDeriv m f x.b‖ ≤ K*x.h⁻¹^(3/2:ℝ)*x.N^Z := by
  have hw := width_le hc
  have hp := crude_pos m hc
  obtain ⟨S,T,K,hS,hT,hK,Z,h⟩ := M.transfer_high lee e A P D pair bg hl hr hz
    (crude_pos (m+1) hc) hd ((zero_lt_one.trans_le hc).trans_le hw.1) m L
  refine ⟨max S T⁻¹,directCost m C+K,hS.trans (le_max_left _ _),add_pos hp hK,m+4+Z,?_⟩
  intro x hn hh f G Q L₀ U free cut Y O ho hs hpair hg hres hm hq hu hf hhi
  have hk := (one_le_inv₀ x.hp).mpr hh
  have h0 := inv_pos.mpr x.hp
  have hn' := zero_lt_one.trans_le x.hn
  have hj (u : ℝ) (h' : |u| ≤ (x.N^3)⁻¹) :=
    direct_jet (m:=m+1) G Q L₀ U pair hpair hc hk ho (hs u h') hg (hres u h') hq (hm u h') hu hf
  rcases le_or_gt x.h⁻¹ x.N with hlo|hup
  · exact (direct_low hk hlo (direct_jet (m:=m) G Q L₀ U pair hpair hc hk ho
      (hs x.b x.hb) hg (hres x.b x.hb) hq (hm x.b x.hb) hu hf)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK.le) (by positivity))
        (pow_le_pow_right₀ x.hn (by omega)) (by positivity) (by positivity))
  have ht : x.h ≤ T :=
    (inv_le_inv₀ hT x.hp).mp (((le_max_right _ _).trans hn).trans hup.le)
  obtain ⟨hq',hi,hfree,hcut,hy,ha,he⟩ := hhi hup
  refine (h x ((le_max_left _ _).trans hn) hh ht f (total G Q L₀ U)
    (sourceAt G Q L₀ U) U (free.comp cut) Y hpair (hu.trans hw.1) ?_ ?_ ?_ ?_ ?_ ?_ hy ha he).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le) (by positivity))
      (pow_le_pow_right₀ x.hn (by omega)) (by positivity) (by positivity))
  · intro w
    exact (hi w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw.1 (by positivity)) (norm_nonneg _))
  · exact fun i h' u hb => (hj u hb).diff i h' u (hs u hb)
  · intro u hb
    exact ((hj u hb).size _ le_rfl).trans_eq (by ring)
  · intro u hb
    rw [hf u (hs u hb),hq']
  · exact fun u hb => free_identity G Q L₀ U free cut u (hfree u hb) (hcut u hb)
  exact fun u hb => field_width G Q L₀ U hc hk ho (hs u hb) hg (hres u hb) hq (hm u hb) hu


#print axioms generator_reduction
end Model
end Helmholtz.Instability.P1Flow

