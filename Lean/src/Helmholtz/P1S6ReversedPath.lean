import Helmholtz.P1S6EarlierPatch
import Helmholtz.P1S6PathActions

/-! Lemma 6.2, lines 2310–2332. Class C. The true signed multiplier on any upstream patch, followed by any remaining physical factors, annihilates a path with an adjacent reversal to every power of h. -/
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

def ReversedPair (e : ℂ) (σ : ℝ) (P Q : Model ℂ) :=
  ∃ r : ℝ, (∀ x ∈ tsupport P.χ, r ≤ σ * inner ℝ e x) ∧
    ∀ x ∈ tsupport Q.χ, σ * inner ℝ e x < r

theorem reversed_pair (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hl : Tendsto t atTop (𝓝 0)) (ha : StrictAnti t)
    (hn : Tendsto (fun i => t i * N i) atTop (𝓝 0))
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hz : ZeroEstimate A) (hp : LocalPrinciple A lee)
    (hL : Localization A) (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i, GPSDirect (t i) (F i))
    (hs : M.Channel e d a b w c) (hσ : |σ| = 1) (hlc : c ≤ l)
    (h₁ : InteriorRegularity) (h₂ : GreenTesting) (h₃ : GradientPlancherel)
    (hm : Moderate t u) (hd : Directional M A t u e d a b w σ l)
    {P Q : Model ℂ} (hP : PatchInside e d a b w P) (hQ : PatchInside e d a b w Q)
    (hrev : ReversedPair e σ P Q) :
    Negligible t (emit Q N (respond M F (emit P N u))) := by
  obtain ⟨r,hr₁,hr₂⟩ := hrev
  have hside (i : ℕ) : ∀ᵐ z ∂area,
      σ * inner ℝ e (coordinates z) < r → emit P N u i z = 0 := by
    filter_upwards [pointwise_ae area (waveValue coordinates P (N i)) (u i)] with z hz
    intro h
    have h₀ : coordinates z ∉ tsupport P.χ := fun h' => h.not_ge (hr₁ _ h')
    rw [emit,waveOp,hz]
    simp [waveValue,(P.q_locally_zero h₀ _).1]
  exact earlier_patch M lee bg hb ht ht' hl ha hk hr hw hz hp hB hu hf hg hs hσ hlc
    (emit_cut P hP N u) (wave_mod P N ht hm) (emit_cone M ht ha hl hn hL P hP hm hd)
    hL h₁ h₂ h₃ hside Q N (fun x hx => ⟨(hQ x hx).1,(hQ x hx).2,hr₂ x hx⟩)

def lastSource (F : ℕ → LocalOp) (N : ℕ → ℝ) (u : ℕ → Waves area) :
    List (Model ℂ) → ℕ → Waves area
  | [] => u
  | [P] => emit P N u
  | P :: Q :: L => lastSource F N (respond M F (emit P N u)) (Q::L)
termination_by L => L.length

theorem visit_prefix (H : List (Model ℂ)) (P : Model ℂ) (L : List (Model ℂ)) :
    lastSource M F N u (H ++ P::L) = lastSource M F N (train M F N u H) (P::L) := by
  induction H generalizing u with
  | nil => rfl
  | cons Q H ih =>
    change lastSource M F N u (Q::(H++P::L)) =
      lastSource M F N (train M F N (respond M F (emit Q N u)) H) (P::L)
    rw [← ih]
    cases H with
    | nil => rw [List.nil_append,lastSource]
    | cons R H => rw [List.cons_append,lastSource]

theorem suffix_small (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hg : ∀ i, GPSDirect (t i) (F i))
    (N : ℕ → ℝ) (hn : Negligible t u) (L : List (Model ℂ)) :
    Negligible t (lastSource M F N u L) := by
  induction L generalizing u with
  | nil => rwa [lastSource]
  | cons P L ih =>
    cases L with
    | nil => rw [lastSource];exact emit_negligible P N hn
    | cons Q L =>
      rw [lastSource]
      exact ih (respond_negligible M bg hb ht ht' hg (emit_negligible P N hn))

theorem reversed_path (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hl : Tendsto t atTop (𝓝 0)) (ha : StrictAnti t)
    (hn : Tendsto (fun i => t i * N i) atTop (𝓝 0))
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hz : ZeroEstimate A) (hp : LocalPrinciple A lee)
    (hL : Localization A) (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i, GPSDirect (t i) (F i))
    (hs : M.Channel e d a b w c) (hσ : |σ| = 1) (hlc : c ≤ l)
    (h₁ : InteriorRegularity) (h₂ : GreenTesting) (h₃ : GradientPlancherel)
    (hm : Moderate t u) (hd : Directional M A t u e d a b w σ l)
    (H : List (Model ℂ)) (hH : ∀ P ∈ H, PatchInside e d a b w P)
    {P Q : Model ℂ} (hP : PatchInside e d a b w P) (hQ : PatchInside e d a b w Q)
    (hrev : ReversedPair e σ P Q) (L : List (Model ℂ)) :
    Negligible t (lastSource M F N u (H ++ P :: Q :: L)) := by
  obtain ⟨hH₁,hH₂⟩ := train_cone M lee bg hb ht ht' hl ha hn hk hr hw hz hp hL hB hu hf hg hs hσ hlc hm hd H hH
  have he := reversed_pair M lee bg hb ht ht' hl ha hn hk hr hw hz hp hL hB hu hf hg hs hσ hlc h₁ h₂ h₃ hH₁ hH₂ hP hQ hrev
  rw [visit_prefix,lastSource]
  cases L with
  | nil => rw [lastSource];exact he
  | cons T L =>
    rw [lastSource]
    exact suffix_small M bg hb ht ht' hg N (respond_negligible M bg hb ht ht' hg he) (T::L)


#print axioms ReversedPair
#print axioms reversed_pair
#print axioms lastSource
#print axioms visit_prefix
#print axioms suffix_small
#print axioms reversed_path
end Cone
end Helmholtz.Instability.P1HS

