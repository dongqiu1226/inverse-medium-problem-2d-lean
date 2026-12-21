import Helmholtz.P1S4CompactCase

/-! Lemma 4.7, C. A large value of the three kernels at just
one pair of points forces the Fourier mismatch. All spatial
conditions are imposed only where the factors are supported. -/
noncomputable section
open Set MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Path
open Helmholtz.P1S4Frequency Helmholtz.P1S4Integral Helmholtz.P1S4Mass
open Helmholtz.P1S4Triple
namespace Helmholtz.P1S4Box

structure Piece (Z B : Set Phase) (T : ℝ) (Φ : Flow) (Ω : Set Plane)
    (r h ρ U G : ℝ) where
  z : Phase
  t : Times
  w : Ends
  inside : (z,t,w) ∈ trials Z B T
  L : Field
  N : Field
  K : Kernel
  coefficient : ℂ
  size : ‖coefficient‖ ≤ U
  kernels : KernelBounds L N K U
  spectral : Spectra L N K U h ρ w
  travel : ∀ a ∈ Ω, ∀ y ∈ Ω, G < ‖L a‖ → G < ‖K a y‖ → G < ‖N y‖ →
    dist (w 0) z ≤ r ∧ dist (w 4) z ≤ r ∧
    dist (w 1).1 (w 2).1 ≤ r ∧ dist (w 3).1 (w 5).1 ≤ r ∧
    dist (Φ (-t 0) (w 0)) (w 1) ≤ r ∧ dist (Φ (t 1) (w 2)) (w 3) ≤ r ∧
    dist (Φ (-t 2) (w 4)) (w 5) ≤ r

variable {Z B : Set Phase} {T r h ρ U G : ℝ} {Φ : Flow} {Ω : Set Plane}

def Piece.value (d : Piece Z B T Φ Ω r h ρ U G) (q v : Field) :=
  d.coefficient * term d.L d.N d.K q v

def Piece.enlarge (d : Piece Z B T Φ Ω r h ρ U G) {U' G' : ℝ}
    (hu : U ≤ U') (hg : G ≤ G') : Piece Z B T Φ Ω r h ρ U' G' where
  z := d.z
  t := d.t
  w := d.w
  inside := d.inside
  L := d.L
  N := d.N
  K := d.K
  coefficient := d.coefficient
  size := d.size.trans hu
  kernels := { d.kernels with
    left := fun x => (d.kernels.left x).trans hu
    middle := fun x y => (d.kernels.middle x y).trans hu
    right := fun y => (d.kernels.right y).trans hu }
  spectral := { d.spectral with
    ampA := fun x => (d.spectral.ampA x).trans hu
    ampB := fun y => (d.spectral.ampB y).trans hu
    ampC := fun x => (d.spectral.ampC x).trans hu
    ampD := fun y => (d.spectral.ampD y).trans hu }
  travel := fun a ha y hy l k n => d.travel a ha y hy
    (hg.trans_lt l) (hg.trans_lt k) (hg.trans_lt n)

theorem estimate (Φ : Flow) (n : Point → ℝ)
    (hΦ : Continuous (Function.uncurry Φ))
    (hadd : ∀ s r x, Φ s (Φ r x) = Φ (s+r) x)
    (hrev : ∀ s x, Φ s (flip x) = flip (Φ (-s) x))
    (T : ℝ) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, ∃ E : ℝ, 0 < E ∧ ∀ u, ‖(Φ u z).2‖^2 / n (Φ u z).1 = E) :
    ∃ r : ℝ, 0 < r ∧ ∀ h ρ ε δ U G Q V : ℝ, 0 < h →
      2*ρ + 2*Real.pi*(2*ε+δ) ≤ r → 0 ≤ U → 0 ≤ G →
      ∀ q v : Field, Mass q ((2*ε+δ)/h) U G Q → Mass v ((2*ε+δ)/h) U G V →
      (∀ a, q a ≠ 0 → a ∈ Ω) → (∀ y, v y ≠ 0 → y ∈ Ω) →
      ∀ d : Piece Z B T Φ Ω r h ρ U G, ‖d.value q v‖ ≤ U^5 * G * Q * V := by
  obtain ⟨r,hr,h₁⟩ := alternatives Φ n hΦ hadd hrev T hz hb he
  refine ⟨r,hr,?_⟩
  intro h ρ ε δ U G Q V hh hs hu hg q v hq hv hq' hv' d
  rw [Piece.value,norm_mul]
  suffices ht : ‖term d.L d.N d.K q v‖ ≤ U^4 * G * Q * V from
    (mul_le_mul d.size ht (norm_nonneg _) hu).trans_eq (by ring)
  by_cases hc : ∀ a ∈ Ω, ∀ y ∈ Ω, ‖d.L a‖ ≤ G ∨ ‖d.K a y‖ ≤ G ∨ ‖d.N y‖ ≤ G
  · exact compact hg hq hv d.kernels hq' hv' hc
  push Not at hc
  obtain ⟨a,ha,y,hy,hl,hk,hn⟩ := hc
  obtain ⟨h₀,h₄,h₁₂,h₃₅,h₂,h₃,h₅⟩ := d.travel a ha y hy hl hk hn
  let Ψ : Fin 3 → Flow := fun _ => Φ
  have hΨ : ∀ j u, |u| ≤ T → ∀ p ∈ B, dist (Φ u p) (Ψ j u p) ≤ r :=
    fun _ _ _ _ _ => by simpa [Ψ] using hr.le
  have hmis : MissBounds d.L d.N d.K Ψ d.t d.w r G :=
    ⟨fun h => False.elim (h.not_ge h₂),fun h => False.elim (h.not_ge h₃),
      fun h => False.elim (h.not_ge h₅)⟩
  exact bound hu hg hq hv d.kernels hmis d.spectral
    (h₁ d.z d.t d.w d.inside h₀ h₄ h₁₂ h₃₅ Ψ hΨ h ρ ε δ hh hs)

#print axioms Piece.enlarge
#print axioms estimate
end Helmholtz.P1S4Box
end
