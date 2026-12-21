import HourFPairCover

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! The detector runs from i to j in the direction opposite to the
incident state. Costs here include the two discarded bilinear terms
and the actual factor k² in the disk testing functional. -/
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {r p i j : ℕ} {h : LensData r p} {F : ℝ → DiskOp} {δ : ℝ}
    {A : Op ℂ LocalOp} {lee : LeeFlow (Phase ℂ)} {B : ℂ → ℂ} {rev : Bool}
    {N k : ℕ → ℝ} {z : ℕ → GlobalWave}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : SphereChart E}

theorem source_port {q : Bool → Slice ℂ} {N k : ℝ} {z : GlobalWave}
    (hz : allSources h F A q rev N k z) :
    ∀ᵐ x ∂(volume : Measure ℂ), z x ≠ 0 → x ∈ port h 0 := by
  obtain ⟨θ,n,hn,hy⟩ := hz
  exact orbit_port h (by omega : 0 < r) hy

theorem source_growth (o : Optics F A lee B) (d : Mesh N k) (m : Margin h δ)
    (hz : ∀ n, allSources h F A (select δ) rev (N n) (k n) (z n)) :
    Moderate (scale k) z := by
  have ht := all_copies o d (m.incident rev) hz
  apply mod_dom (ht 0 (by positivity)).bound
  intro n
  exact ((congrArg norm (restored h (z n) (source_port (hz n)))).symm.trans
    (extend_norm _)).le

theorem mod_prefactor (d : Mesh N k) :
    Moderate (scale k) (fun n => ‖((k n)⁻¹^2)⁻¹‖) := by
  simpa only [← inv_pow,inv_inv] using mod_norm (mod_k_sq d)

set_option maxHeartbeats 2200000 in
theorem observe_detector (o : Optics F A lee B) (W : WeylLocal A)
    (rt : RoundTheory A S) (P : PairingTheory A)
    (d : Mesh N k) (m : Margin h δ) (θ : ℕ → Angle)
    (hz : ∀ n, allSources h F A (select δ) rev (N n) (k n) (z n))
    (hi : i < 2^r) (hj : j < 2^r) (hh : Hop (!rev) i j) :
    ∃ ε : ℕ → ℝ, Negligible (scale k) ε ∧
      ∀ n, ReadChart S r (k n) (totalSeq h F k θ n) (z n) i j (ε n) := by
  let V := directedSeq h F A (wider δ) (!rev) k θ
  have hc := all_copies o d (m.incident rev) hz
  have hm := source_growth o d m hz
  have h₁ := detector_pair o W P d m θ hj (hc j hj)
  have h₂ := detector_pair o W P d m θ hi (hc i hi)
  obtain ⟨hu,hr⟩ := projected_quasi o W d (m.detector rev) θ
  have hx := hu.restrict (show corridor h (min i j) ⊆ channelSet h from
    fun _ h' => corridor_plateau h (hh.valid hi hj) h')
  obtain ⟨ζ,hζ,H⟩ := observe_hop o rt d m (m.detector rev).lower hh hi hj hx hr
    (mod_const _ (rectRead h j)) (fun _ => rect_observes h j)
  have htail := (rapid_norm h₁).add (rapid_norm h₂)
  have hd := rapid_left d.pos (mod_prefactor d)
    (rapid_left d.pos (mod_const _ ‖gamma‖)
      ((rapid_left d.pos (mod_norm hm) hζ).add htail))
  refine ⟨_,hd,?_⟩
  intro n
  have he := H n
  rw [rect_relabel h hj] at he
  exact ⟨V n,rectOp h,ζ n,reset h _ (source_port (hz n)),he,le_rfl⟩

theorem observe_incident (o : Optics F A lee B) (W : WeylLocal A)
    (rt : RoundTheory A S) (d : Mesh N k) (m : Margin h δ) (θ : ℕ → Angle)
    (rev : Bool) (hj : j+1 < 2^r) :
    ∃ ε : ℕ → ℝ, Negligible (scale k) ε ∧ ∀ n,
      let U := directedSeq h F A δ rev k θ n
      let X := incoming r (spacing r) (panels h (N n)) U
      DirectedChart S r (k n) rev (X j) (X (j+1)) (ε n) := by
  obtain ⟨hu,hr⟩ := projected_quasi o W d (m.incident rev) θ
  exact adjacent o rt d m (m.incident rev).lower hj
    (hu.restrict (fun _ hz => corridor_plateau h hj hz)) hr

theorem observe_response (o : Optics F A lee B) (rt : RoundTheory A S)
    (d : Mesh N k) (m : Margin h δ)
    (hz : ∀ n, allSources h F A (select δ) rev (N n) (k n) (z n))
    (hi : i < 2^r) (hj : j+1 < 2^r) (hne : i ≠ j) (hne' : i ≠ j+1) :
    ∃ ε : ℕ → ℝ, Negligible (scale k) ε ∧ ∀ n,
      let X := traceAt r (panels h (N n)) (R (medium h) (F (k n))) i (z n)
      DirectedChart S r (k n) rev (X j) (X (j+1)) (ε n) := by
  have h₀ := all_copies o d (m.incident rev) hz i hi
  exact adjacent o rt d m (m.incident rev).lower hj
    (h₀.free_field o d hne hne') (h₀.response_rays o d (m.incident rev))

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
