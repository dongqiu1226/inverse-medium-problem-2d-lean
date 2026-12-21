import WFC1Window
import WFC1Detector
import DeliveryC
import PaperC

/-! Section 6, lines 2394–2479. A common spherical spectral resolution
for all hops in a window. Only the chart cutoffs, endpoints and local
residuals are allowed to vary. Physical realization of these cutoffs,
the source-neighbour comparison and the upstream/off-axis estimates
are still project obligations, not literature axioms. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
structure SphereChart (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  D : ℕ → Submodule ℂ E
  U : ℝ → E →L[ℂ] E
  P : E →L[ℂ] E
  degrees : Degrees D U P

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]

def LocalChartData (S : SphereChart E) (ν : ℝ) (x y : X) (ε : ℝ) : Prop :=
  ∃ (C B : E →L[ℂ] E) (A : E →L[ℂ] X) (w d : E) (K η : ℝ),
    0 ≤ K ∧ 0 ≤ η ∧
    (∀ s ∈ Icc (0:ℝ) π, ∀ v, ‖A (S.U s (C v))‖ ≤ K * ‖v‖) ∧
    (∀ s ∈ Icc (0:ℝ) π, ∀ v, ‖A (S.U s (C (v-B v)))‖ ≤ η * ‖v‖) ∧
    A (S.U π (C w)) - Helmholtz.Optimality.AngularParity.turn (-(π*ν)) • A (C w) =
      (-Complex.I) • (∫ t in (0:ℝ)..π, localizedKernel S.U C A ν d t) ∧
    ‖x-A (C w)‖ + (K*‖B d‖+η*‖d‖)*π + ‖y-A (S.P (C w))‖ ≤ ε

def DirectedChart (S : SphereChart E) (r : ℕ) (k : ℝ) (rev : Bool)
    (v w : X) (ε : ℝ) : Prop :=
  LocalChartData S (parameter (frequency r) k) (if rev then v else w)
    (if rev then w else v) ε

theorem chart_half {S : SphereChart E} {r : ℕ} {k ε : ℝ} {rev : Bool}
    {v w : X} (h : DirectedChart S r k rev v w ε) :
    Half rev (clock r k) v w ε := by
  obtain ⟨C,B,A,f,d,K,η,hK,hη,hn,hf,hd,he⟩ := h
  have ht := (localized_half S.degrees C B A (parameter (frequency r) k) f d
    (if rev then v else w) (if rev then w else v)
    hK hη le_rfl le_rfl hn hf hd le_rfl le_rfl).trans he
  have hc : clock r k = Sphere.factor (parameter (frequency r) k) :=
    P1Strip.WFC1.strip_phase k (frequency r)
  rw [hc]
  cases rev <;> exact ht

theorem half_of_ratio {c : ℂ} (hc : ‖c‖ = 1) {rev : Bool} {v w : X}
    {ε : ℝ} (i : ℕ)
    (h : ‖w - (carrier rev c (i+1)/carrier rev c i) • v‖ ≤ ε) :
    Half rev c v w ε := by
  rw [carrier_next hc] at h
  cases rev with
  | false => exact h
  | true =>
    have hn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];exact one_ne_zero)
    change ‖w - c⁻¹ • v‖ ≤ ε at h
    have ht := norm_smul c (w - c⁻¹ • v)
    rw [smul_sub,smul_inv_smul₀ hn,hc,one_mul,norm_sub_rev] at ht
    exact ht.le.trans h

variable {r p : ℕ} (h : LensData r p) (F : ℝ → DiskOp)
    (A : Op ℂ LocalOp) (q : Bool → Slice ℂ)

def PacketCover (u : Waves area) (k : ℝ) (rev : Bool) (ε : ℝ) :=
  ∃ δ : ℝ, 0 ≤ δ ∧ 2 * δ * ‖majorant (disk_pieces h 0)‖ ≤ ε ∧
    ∀ j, j+1 < 2^r → ∃ (s : Finset ℕ) (a : ℕ → ℂ),
      ∀ᵐ z ∂(volume : Measure ℂ), lensPatch r h.W 0 (chart.symm z) ≠ 0 →
        ∀ i ∈ ({j,j+1} : Finset ℕ),
          ‖extendDisk u ((move (spacing r))^[i] z) -
            orientedPacket r k rev s a ((move (spacing r))^[i] z)‖ ≤ δ

/-- Localize the opposite cone in the *detector field*, before pairing
with a reachable source. The pieces not in this cone are only required
to be small after the bilinear pairing. -/
def ReadChart (S : SphereChart E) (r : ℕ) (k : ℝ) (v : Waves area)
    (z : GlobalWave) (i j : ℕ) (ε : ℝ) : Prop :=
  let L := spacing r
  ∃ (d : Waves area) (Q : GlobalWave →L[ℂ] GlobalWave) (δ : ℝ),
    (∀ f : GlobalWave, ∀ᵐ t ∂(volume : Measure ℂ), z t ≠ 0 → f t = (Q f) t) ∧
    LocalChartData S (parameter (frequency r) k) (Q (localSource L j d))
      (Q (localSource L i d)) δ ∧
    ‖((k⁻¹)^2)⁻¹‖ * (‖gamma‖ * (‖z‖ * δ +
      (‖bilinear (v-d) (liftPatch L j z)‖ + ‖bilinear (v-d) (liftPatch L i z)‖))) ≤ ε

theorem read_chart_estimate {S : SphereChart E} {r : ℕ} {k ε : ℝ}
    {v : Waves area} {z : GlobalWave} {i j : ℕ} (data : ReadChart S r k v z i j ε) :
    ‖testing k⁻¹ gamma v (liftPatch (spacing r) j z) -
      clock r k • testing k⁻¹ gamma v (liftPatch (spacing r) i z)‖ ≤ ε := by
  obtain ⟨d,Q,δ,hQ,hd,he⟩ := data
  let f := localSource (spacing r) j d - clock r k • localSource (spacing r) i d
  have hf : ‖Q f‖ ≤ δ := by
    unfold f
    rw [map_sub,map_smul]
    exact chart_half (rev:=false) (r:=r) (k:=k) (S:=S)
      (v:=Q (localSource (spacing r) i d)) (w:=Q (localSource (spacing r) j d)) hd
  refine (detector_error v d (spacing r) k⁻¹ i j z (clock r k) gamma
    (clock_unit r k) (Q f) (hQ f)).trans (le_trans ?_ he)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left hf (norm_nonneg _)) le_rfl

def ChartPieces (S : SphereChart E) (N k : ℝ) (x y : Angle) (n : ℕ)
    (rev : Bool) (ε : ℝ) : Prop :=
  let M := diskModel h.model
  let G := R M (F k)
  let P := panels h N
  let u := projected M A (q rev) (F k) k⁻¹ y
  let v := total M (F k) k⁻¹ (x+az π)
  let a := incoming r (spacing r) P u
  let O := reachable r k P G u rev
  (PacketCover h u k rev ε ∨
    ∀ j, j+1 < 2^r → DirectedChart S r k rev (a j) (a (j+1)) ε) ∧
  (∀ z, O n z → ∀ j, j+1 < 2^r →
    if rev then ReadChart S r k v z j (j+1) ε else ReadChart S r k v z (j+1) j ε) ∧
  ∀ m < n, ∀ z, O m z →
    NearSource r P G rev z ε ∧
    (∀ i < 2^r, ∀ j, j+1 < 2^r → follows rev i j → follows rev i (j+1) →
      i ≠ j → i ≠ j+1 → DirectedChart S r k rev
        (traceAt r P G i z j) (traceAt r P G i z (j+1)) ε) ∧
    ∀ i < 2^r, ∀ j < 2^r, ¬follows rev i j → ‖P j (G (liftPatch (spacing r) i z))‖ ≤ ε

set_option maxHeartbeats 2000000 in
theorem short_of_chart {S : SphereChart E} {N k ε : ℝ} {x y : Angle} {n : ℕ}
    {rev : Bool} (data : ChartPieces h F A q S N k x y n rev ε) :
    ShortWaves h F A q N k x y n rev ε := by
  obtain ⟨ha,hb,hs⟩ := data
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rcases ha with ⟨δ,hδ,he,hcov⟩ | hsph
    · let u := projected (diskModel h.model) A (q rev) (F k) k⁻¹ y
      have hh := incoming_from_packets r h.W (diskModel h.model) h.W_pos rfl
        (disk_frequency h) N k u rev hδ hcov
      exact half_of_ratio (clock_unit r k) j ((hh j hj).trans he)
    · exact chart_half (hsph j hj)
  · intro z hz j hj
    have hd := hb z hz j hj
    cases rev <;> exact read_chart_estimate (S:=S) (r:=r) (k:=k) hd
  · intro m hm z hz
    obtain ⟨near,clear,up⟩ := hs m hm z hz
    exact ⟨near,fun i hi j hj h₁ h₂ h₃ h₄ =>
      chart_half (clear i hi j hj h₁ h₂ h₃ h₄),up⟩

theorem window_of_chart (S : SphereChart E)
    (hg : ∀ k : ℝ, 1 ≤ k → GPSDirect k⁻¹ (F k))
    (data : ∀ j : ℕ, 3 ≤ j → ∀ a : ℝ, 0 < a →
      ∃ D N₀ : ℝ, 0 < D ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^j), ∀ x y,
      ∀ n : ℕ, (n+1)%2 = 1 → n+1 < 2*r →
      ‖readTerm (diskModel h.model) N k (F k) n x
        (offAxis (diskModel h.model) k (F k) A (q false) (q true) y)‖ ≤ D*N^(-a) ∧
      ∀ rev, ChartPieces h F A q S N k x y n rev (D*N^(-a))) :
    LocalWindow h F A q := by
  apply derived_window h F A q hg
  intro j hj a ha
  obtain ⟨D,N₀,hD,h₀,hw⟩ := data j hj a ha
  refine ⟨D,N₀,hD,h₀,?_⟩
  intro N hN k hk x y n ho hl
  obtain ⟨hoff,hc⟩ := hw N hN k hk x y n ho hl
  exact ⟨hoff,fun rev => short_of_chart h F A q (hc rev)⟩

end Helmholtz.Instability.P1HS.Cone.WFC1
end
