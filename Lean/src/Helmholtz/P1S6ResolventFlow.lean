import Helmholtz.P1S6LocalClosure
import Helmholtz.P1S6IncomingEmpty

/-! Lemma 6.2, lines 2310–2332. Class C. Propagation of the physical inverse from the local real-principal-type theorem, without any outgoing or global propagation assumption on the inverse. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


open TestSpace Hankel
variable (M : Model ℂ) (lee : LeeFlow (Phase ℂ))
  {t : ℕ → ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  {F : ℕ → LocalOp} {u : ℕ → Waves area} {A : Op ℂ LocalOp}

/-- Local form of Zworski, Semiclassical Analysis, §§8.3–8.4 and Theorem 12.5.
Both fields are arbitrary. Neither an inverse nor radiation or an escape
condition occurs in the local microlocal input. -/
def LocalPrinciple (A : Op ℂ LocalOp) (lee : LeeFlow (Phase ℂ)) : Prop :=
  ∀ M : Model ℂ, (∀ z, 0 < 1 + M.r z) →
  ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → StrictAnti t → Tendsto t atTop (𝓝 0) →
  ∀ v g : ℕ → Waves area, Moderate t v → Moderate t g →
  (∀ i, Weak insertTest (freeDifferential (t i)) (baseOp area coordinates M) (v i) (g i)) →
  M.localFlow lee (WF A t v) (WF A t g)

theorem resolvent_rel (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hl : Tendsto t atTop (𝓝 0)) (ha : StrictAnti t)
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hz : ZeroEstimate A) (hp : LocalPrinciple A lee)
    (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i, GPSDirect (t i) (F i))
    (hsrc : ∀ i, sourceCut (u i) = u i) (hm : Moderate t u)
    {x : ℂ × ℂ} (hd : ‖x.1‖ ≤ 1/2) (hx : x ∈ WF A t (fun i => R M (F i) (u i))) :
    x ∈ WF A t u ∨ ∃ y ∈ WF A t u, ‖y.1‖ ≤ 5/2 ∧ M.Char y ∧
      ∃ s ∈ Ioc (0:ℝ) 19, M.frozen lee 1 0 s y = x := by
  have h₁ := incoming_empty M bg hb ht ht' hl hk hr hw hz hB hu hf hg hsrc hm
  have h₂ : Moderate t (fun i => R M (F i) (u i)) :=
    hm.act (R:=fun i => R M (F i)) ht (d:=1) (by norm_num : (0:ℝ) ≤ 93)
      (fun i => by rw [pow_one]; exact (background_eq M bg hb (ht i) (ht' i) (hg i)).2)
  have h₃ := hp M (fun z => by linarith [(bg.range z).1]) t ht ha hl _ _ h₂ hm
    (fun i => background_weak M bg hb (ht i) (ht' i) (hg i) hu (hf i) _)
  have h₄ := M.preceding_source lee bg (closed_WF _ _ _) h₃
    (fun y hy hj hn hv => disjoint_left.mp h₁ hy ⟨by linarith,by linarith,hn,hv⟩) hx hd
  rcases h₄ with h₄ | ⟨hc,r,hr',hd',hy⟩
  · exact Or.inl h₄
  refine Or.inr ⟨_,hy,hd',M.char_flow lee hc r,-r,⟨neg_pos.mpr hr'.2,by linarith [hr'.1]⟩,?_⟩
  rw [M.frozen_group,add_neg_cancel,M.frozen_init]


#print axioms LocalPrinciple
#print axioms resolvent_rel
end Cone
end Helmholtz.Instability.P1HS

