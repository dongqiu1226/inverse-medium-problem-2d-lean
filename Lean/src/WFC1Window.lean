import WFC1Odd
import WFC1Bounds
import WFC1Transport

/-! Section 6.2. The operator growth in LocalWindow follows from the
background GPS estimate. This leaves the local wave estimates and the
off-axis remainder. The near-source comparison involves no phase. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Strip Helmholtz.Instability.Patch
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    {r p : ℕ} (h : LensData r p) (F : ℝ → DiskOp)
    (A : Op ℂ LocalOp) (q : Bool → Slice ℂ)
    {B : ℂ → ℂ}

def panels (N : ℝ) (i : ℕ) : LocalOp := waveOp area coordinates (disk_pieces h i) N

def ShortWaves (N k : ℝ) (x y : Angle) (n : ℕ) (rev : Bool) (ε : ℝ) : Prop :=
  let M := diskModel h.model
  let G := R M (F k)
  let P := panels h N
  let u := projected M A (q rev) (F k) k⁻¹ y
  let v := diskTests M k (F k) x
  let a := incoming r (spacing r) P u
  let O := reachable r k P G u rev
  (∀ j, j+1 < 2^r → Half rev (clock r k) (a j) (a (j+1)) ε) ∧
  (∀ z, O n z → ∀ j, j+1 < 2^r → Half (!rev) (clock r k)
    (v (liftPatch (spacing r) j z)) (v (liftPatch (spacing r) (j+1) z)) ε) ∧
  ∀ m < n, ∀ z, O m z →
    NearSource r P G rev z ε ∧ ClearSegment r P G rev z (clock r k) ε ∧
    ∀ i < 2^r, ∀ j < 2^r, ¬follows rev i j → ‖P j (G (liftPatch (spacing r) i z))‖ ≤ ε

def WaveWindow : Prop :=
  let M := diskModel h.model
  ∀ j : ℕ, 3 ≤ j → ∀ a : ℝ, 0 < a →
    ∃ E N₀ : ℝ, 0 < E ∧ 1 ≤ N₀ ∧
    ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^j), ∀ x y,
    ∀ n : ℕ, (n+1)%2 = 1 → n+1 < 2*r →
    ‖readTerm M N k (F k) n x (offAxis M k (F k) A (q false) (q true) y)‖ ≤ E*N^(-a) ∧
    ∀ rev, ShortWaves h F A q N k x y n rev (E*N^(-a))

set_option maxHeartbeats 1800000 in
theorem derived_window (hg : ∀ k : ℝ, 1 ≤ k → GPSDirect k⁻¹ (F k))
    (hw : WaveWindow h F A q) : LocalWindow h F A q := by
  let M := diskModel h.model
  obtain ⟨bg,hb,_⟩ := disk_margin h
  obtain ⟨C,hC,hB⟩ := uniform_bounds M bg hb (disk_pieces h) r gamma
  intro j hj a ha
  obtain ⟨E,N₀,hE,h₀,hdata⟩ := hw j hj a ha
  refine ⟨C,E,N₀,hC,hE,h₀,?_⟩
  intro N hn k hk
  have h₁ : 1 ≤ k := (one_le_pow₀ (h₀.trans hn)).trans hk.1
  obtain ⟨ht,hp⟩ := hB k h₁ (F k) (hg k h₁)
  have hle : C*k^3 ≤ C*N^(3*j) := by
    rw [Nat.mul_comm, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h₁) hk.2 _)
      (zero_le_one.trans hC)
  refine ⟨fun i hi => (hp N i hi).trans hle,fun x y =>
    ⟨(ht (x+az π)).trans hle,?_⟩⟩
  intro n ho hl
  obtain ⟨hoff,hax⟩ := hdata N hn k hk x y n ho hl
  refine ⟨hoff,fun rev => ?_⟩
  obtain ⟨hi,hd,hs⟩ := hax rev
  exact local_of_segments hi hd (fun m hm z hz => (hs m hm z hz).1)
    (fun m hm z hz => (hs m hm z hz).2.1) (fun m hm z hz => (hs m hm z hz).2.2)

theorem odd_of_waves (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k))
    (hw : WaveWindow h F A q) :
    OddVariationsGoal r (commonScatter (diskModel h.model) F)
      (includeHS (Y := Waves arc) basis) :=
  odd_on_disk basis h F A q hu hf (derived_window h F A q (fun k hk => (hf k hk).2) hw)

#print axioms derived_window
#print axioms odd_of_waves
end Helmholtz.Instability.P1HS.Cone.WFC1
