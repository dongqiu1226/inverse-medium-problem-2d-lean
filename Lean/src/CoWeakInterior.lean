import CoCutEquation

/- Paper Lemma 4.5 (1061–1068). B interfaces for the flat Laplacian
and ordinary two dimensional Sobolev embedding. They have no optical
coefficient, frequency band, scattering field or desired gain.
The two disks are separated by an absolute unit of distance. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Concentration.Virial

open scoped ContDiff

def testIn (L : ℝ) (φ : Wave) :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball (0:Plane) L

def partialTest (i : Fin 2) (φ : Wave) : Wave :=
  fun x => fderiv ℝ φ x (Helmholtz.Concentration.basisVec i)

def weakFirst (L : ℝ) (f g : Space) (i : Fin 2) :=
  ∀ φ : Wave, testIn L φ →
    (∫ x : Plane, f x * partialTest i φ x) = -(∫ x : Plane, g x * φ x)

def vanishesOutside (L : ℝ) (u : Space) :=
  ∀ᵐ x : Plane, L ≤ ‖x‖ → u x = 0

def scaledH2 (L h : ℝ) (u : Wave) (A : ℝ) : Prop :=
  ∃ (w : Space) (v : Fin 2 → Space) (G : Fin 2 → Fin 2 → Space),
    agreesOn u w L ∧ vanishesOutside L w ∧
    (∀ i, weakFirst L w (v i) i ∧ vanishesOutside L (v i)) ∧
    (∀ i j, weakFirst L (v i) (G i j) j ∧ vanishesOutside L (G i j)) ∧
    ‖w‖ + h*(∑ i, ‖v i‖) + h^2*(∑ i, ∑ j, ‖G i j‖) ≤ A

def lapGraph (h : ℝ) (w B : Wave) :=
  ∀ φ : Wave, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    let f := fun x => w x * (-((h:ℂ)^2)*lap φ x) - B x * φ x
    Integrable f volume ∧ (∫ x : Plane, f x) = 0

def flatInterior (L A : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (w B : Wave) (w₀ B₀ : Space),
    Continuous w → Continuous B → agreesOn w w₀ (L+1) → agreesOn B B₀ (L+1) →
    lapGraph h w B → scaledH2 L h w (A*(‖w₀‖+‖B₀‖))

def scaledEmbedding (L A : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (w : Wave) (P : ℝ),
    Continuous w → scaledH2 L h w P →
    ∀ x : Plane, ‖x‖ ≤ L-1 → h*‖w x‖ ≤ A*P

theorem scaledH2.mono {L h A B : ℝ} {u : Wave} (ha : scaledH2 L h u A) (hab : A ≤ B) :
    scaledH2 L h u B := by
  obtain ⟨w,v,G,hw,h₁,h₂,h₃,h₄⟩ := ha
  exact ⟨w,v,G,hw,h₁,h₂,h₃,h₄.trans hab⟩

def lapSource (h k : ℝ) (n : Medium) (d F : Wave) : Wave :=
  fun x => (((h*k)^2:ℝ):ℂ)*((n x:ℂ)*d x + F x)

theorem to_lapGraph {h k : ℝ} {n : Medium} {d F : Wave} (hk : 0 < k)
    (he : forced (1/k) n d F) : lapGraph h d (lapSource h k n d F) := by
  intro φ hφ ht
  obtain ⟨hi,ha⟩ := he φ hφ ht
  have hn : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hi' : (fun x => d x * (-((h:ℂ)^2)*lap φ x) - lapSource h k n d F x * φ x) =
      fun x => (((h*k)^2:ℝ):ℂ)*(d x*testAction (1/k) n φ x - F x*φ x) := by
    funext x
    unfold lapSource testAction
    push_cast
    field_simp
    <;> ring
  change Integrable (fun x => d x * (-((h:ℂ)^2)*lap φ x) - lapSource h k n d F x * φ x) volume ∧
    (∫ x : Plane, d x * (-((h:ℂ)^2)*lap φ x) - lapSource h k n d F x * φ x) = 0
  rw [hi']
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,ha,mul_zero]

#print axioms scaledH2.mono
#print axioms to_lapGraph
end Helmholtz.Paper.SmoothRows
end
