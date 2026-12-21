import Helmholtz.P1S6FourierSupport
import Helmholtz.P1S6Oriented

/-! Lemma 6.2, lines 2310–2332. Class C. For a patch coefficient with arbitrary real sign, multiplication resets the source support and the outgoing response retains the signed characteristic cone. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone

open Hankel
variable (M : Model ℂ) (lee : LeeFlow (Phase ℂ))
  {t : ℕ → ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  {F : ℕ → LocalOp} {u : ℕ → Waves area} {A : Op ℂ LocalOp}
variable {e d : ℂ} {a b w c σ l : ℝ}
variable {N : ℕ → ℝ}

def PatchInside (e d : ℂ) (a b w : ℝ) (P : Model ℂ) :=
  ∀ z ∈ tsupport P.χ, ‖z‖ ≤ 1/2 ∧ InStrip e d z a b w

def Directional (A : Op ℂ LocalOp) (t : ℕ → ℝ) (u : ℕ → Waves area)
    (e d : ℂ) (a b w σ l : ℝ) :=
  ∀ x ∈ WF A t u, ‖x.1‖ ≤ 1/2 → InStrip e d x.1 a b w →
    M.Char x ∧ l ≤ σ * inner ℝ e x.2

def emit (P : Model ℂ) (N : ℕ → ℝ) (u : ℕ → Waves area) :=
  fun i => waveOp area coordinates P (N i) (u i)

def respond (F : ℕ → LocalOp) (u : ℕ → Waves area) :=
  fun i => R M (F i) (u i)

theorem emit_cut (P : Model ℂ) (hs : PatchInside e d a b w P)
    (N : ℕ → ℝ) (u : ℕ → Waves area) (i : ℕ) :
    sourceCut (emit P N u i) = emit P N u i := by
  unfold emit sourceCut waveOp
  apply pointwise_fix
  intro y
  by_cases h : coordinates y ∈ tsupport P.χ
  · rw [shade_value coordinates (hs _ h).1,one_mul]
  simp [waveValue,(P.q_locally_zero h _).1]

theorem emit_cone (ht : ∀ i, 0 < t i) (ha : StrictAnti t) (hl : Tendsto t atTop (𝓝 0))
    (hn : Tendsto (fun i => t i * N i) atTop (𝓝 0)) (hL : Localization A)
    (P : Model ℂ) (hs : PatchInside e d a b w P)
    (hm : Moderate t u) (hd : Directional M A t u e d a b w σ l) :
    ∀ y ∈ WF A t (emit P N u), ‖y.1‖ ≤ 5/2 →
      InStrip e d y.1 a b w ∧ M.Char y ∧ l ≤ σ * inner ℝ e y.2 := by
  intro y hy h₁
  obtain ⟨hh,hy'⟩ := wave_front P ht ha hl hn hL hm (x:=y) (by linarith) hy
  obtain ⟨h₂,h₃⟩ := hs _ hh
  exact ⟨h₃,hd y hy' h₂ h₃⟩

theorem direction_step (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hl : Tendsto t atTop (𝓝 0)) (ha : StrictAnti t)
    (hn : Tendsto (fun i => t i * N i) atTop (𝓝 0))
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hz : ZeroEstimate A) (hp : LocalPrinciple A lee)
    (hL : Localization A) (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i, GPSDirect (t i) (F i))
    (hs : M.Channel e d a b w c) (hσ : |σ| = 1) (hlc : c ≤ l)
    (P : Model ℂ) (hs' : PatchInside e d a b w P)
    (hm : Moderate t u) (hd : Directional M A t u e d a b w σ l) :
    Directional M A t (respond M F (emit P N u)) e d a b w σ l := by
  intro x hx hx' hi
  have hh := oriented M lee bg hb ht ht' hl ha hk hr hw hz hp hB hu hf hg hs hσ hlc
    (emit_cut P hs' N u) (wave_mod P N ht hm)
    (emit_cone M ht ha hl hn hL P hs' hm hd) hx' hi hx
  exact ⟨hh.1,hh.2.1⟩


#print axioms PatchInside
#print axioms Directional
#print axioms emit
#print axioms respond
#print axioms emit_cut
#print axioms emit_cone
#print axioms direction_step
end Cone
end Helmholtz.Instability.P1HS

