import Helmholtz.P1S6ListDescent
import Helmholtz.P1S6PathPairing
import Helmholtz.P1S6ReversedPath

/-! Lemma 6.2, lines 2310–2332. Class C. Every summand of the physical bilinear form with nonmonotone visits is negligible. The order is arbitrary, hence includes reverse order without a second argument. -/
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

variable {ι : Type} [LinearOrder ι]

theorem unordered (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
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
    (P : ι → Model ℂ) (hP : ∀ i, PatchInside e d a b w (P i))
    (hsep : ∀ i j, j < i → ReversedPair e σ (P i) (P j))
    (L : List ι) (hbad : ¬ L.Pairwise (· ≤ ·)) :
    Negligible t (lastSource M F N u (L.map P)) := by
  obtain ⟨H,i,j,T,he,hj⟩ := descent L hbad
  rw [he,List.map_append,List.map_cons,List.map_cons]
  exact reversed_path M lee bg hb ht ht' hl ha hn hk hr hw hz hp hL hB hu hf hg hs hσ hlc h₁ h₂ h₃
    hm hd (H.map P) (fun Q hQ => by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hQ
      exact hP z) (hP i) (hP j) (hsep i j hj) (T.map P)

theorem unordered_pairing (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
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
    (P : ι → Model ℂ) (hP : ∀ i, PatchInside e d a b w (P i))
    (hsep : ∀ i j, j < i → ReversedPair e σ (P i) (P j))
    (L : List ι) (hbad : ¬ L.Pairwise (· ≤ ·))
    {v : ℕ → Waves area} (hv : Moderate t v) (z : ℂ) :
    Negligible t (fun i => (t i^2)⁻¹ • (z * bilinear (v i) (lastSource M F N u (L.map P) i))) :=
  bilinear_small ht hv (unordered M lee bg hb ht ht' hl ha hn hk hr hw hz hp hL hB hu hf hg hs hσ hlc h₁ h₂ h₃ hm hd P hP hsep L hbad) 2 z


#print axioms unordered
#print axioms unordered_pairing
end Cone
end Helmholtz.Instability.P1HS

