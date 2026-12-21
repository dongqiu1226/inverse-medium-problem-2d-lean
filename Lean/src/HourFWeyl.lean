import HourFSymbol

/-! Zworski, Semiclassical Analysis, Chapters 4, 8 and 12. We isolate
the universal all-orders Weyl composition rule in the case of a zero
symbol expansion and the microsupport inclusion for a complement.
The gate, the plateau and the directional inequalities are not part of
those inputs. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def RapidOn (D : Set ℂ) (t : ℕ → ℝ) (g : ℕ → Waves area) : Prop :=
  ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
    Negligible t (fun m => spatial φ (g m))

def Quasimode (M : Model ℂ) (D : Set ℂ) (t : ℕ → ℝ) (u : ℕ → Waves area) : Prop :=
  Moderate t u ∧ ∃ g : ℕ → Waves area, Moderate t g ∧ RapidOn D t g ∧
    ∀ m, Weak insertTest (freeDifferential (t m)) (baseOp area coordinates M) (u m) (g m)

abbrev applySymbol (A : Op ℂ LocalOp) (t : ℕ → ℝ) (q : Slice ℂ) (u : ℕ → Waves area) :=
  fun m => realOp A (t m) q (u m)

structure WeylLocal (A : Op ℂ LocalOp) : Prop where
  /-- Weyl expansion on the open set of a weak quasimode. Local terms are the
  Poisson bracket of the kinetic energy and the odd potential jets. -/
  zero_expansion : ∀ (M : Model ℂ) (D : Set ℂ), M.Background → IsOpen D →
    closure D ⊆ Metric.ball (0:ℂ) 4 →
    ∀ (t : ℕ → ℝ), (∀ m, 0 < t m) → StrictAnti t → Tendsto t atTop (𝓝 0) →
    ∀ u : ℕ → Waves area, Quasimode M D t u →
    ∀ q : Slice ℂ, ContDiff ℝ ∞ q → HasCompactSupport q →
    (∀ x : ℂ × ℂ, x.1 ∈ D → M.Char x → ∀ᶠ y in 𝓝 x, ZeroBrackets M q y) →
    ∃ g : ℕ → Waves area, Moderate t g ∧ RapidOn D t g ∧
      ∀ m, Weak insertTest (freeDifferential (t m)) (baseOp area coordinates M)
        (applySymbol A t q u m) (g m)
  /-- Local microsupport of I−Op(q). -/
  complement : ∀ (t : ℕ → ℝ), (∀ m, 0 < t m) → StrictAnti t → Tendsto t atTop (𝓝 0) →
    ∀ u : ℕ → Waves area, Moderate t u →
    ∀ q : Slice ℂ, ContDiff ℝ ∞ q → HasCompactSupport q →
    ∀ x : ℂ × ℂ, ‖x.1‖ < 4 → (∀ᶠ y in 𝓝 x, q y = 1) →
      x ∉ WF A t (fun m => u m - applySymbol A t q u m)

variable {r p i j : ℕ} {h : LensData r p} {F : ℝ → DiskOp} {δ c l : ℝ}
    {A : Op ℂ LocalOp} {lee : LeeFlow (Phase ℂ)} {B : ℂ → ℂ}
    {rev : Bool} {N k t : ℕ → ℝ} {u v : ℕ → Waves area}

theorem RapidOn.of_zero {D : Set ℂ}
    (h : ∀ m, ∀ᵐ z ∂area, coordinates z ∈ D → u m z = 0) : RapidOn D t u := by
  intro φ _ _ hh n
  exact ⟨0,Eventually.of_forall fun m => by simp [spatial_zero hh (h m)]⟩

theorem RapidOn.sub {D : Set ℂ} (hu : RapidOn D t u) (hv : RapidOn D t v) :
    RapidOn D t (fun m => u m - v m) := by
  intro φ hs hc hh n
  simp only [map_sub]
  exact (hu φ hs hc hh n).sub (hv φ hs hc hh n)

theorem Quasimode.sub {D : Set ℂ} {M : Model ℂ} (hu : Quasimode M D (scale k) u)
    (hv : Quasimode M D (scale k) v) (d : Mesh N k) :
    Quasimode M D (scale k) (fun m => u m - v m) := by
  obtain ⟨hm,g,hg,hg',hw⟩ := hu
  obtain ⟨hn,f,hf,hf',hw'⟩ := hv
  refine ⟨hm.sub hn d.pos d.upper,fun m => g m - f m,hg.sub hf d.pos d.upper,hg'.sub hf',?_⟩
  intro m φ
  rw [inner_sub_right,inner_sub_right,hw m φ,hw' m φ]

theorem Quasimode.restrict {D D' : Set ℂ} {M : Model ℂ} (hu : Quasimode M D t u)
    (hh : D' ⊆ D) : Quasimode M D' t u := by
  obtain ⟨hm,g,hg,hg',hw⟩ := hu
  exact ⟨hm,g,hg,fun φ hs hc hs' => hg' φ hs hc (hs'.trans hh),hw⟩

abbrev totalSeq (h : LensData r p) (F : ℝ → DiskOp) (k : ℕ → ℝ) (θ : ℕ → Angle) :=
  fun m => total (medium h) (F (k m)) (scale k m) (θ m)

abbrev directedSeq (h : LensData r p) (F : ℝ → DiskOp) (A : Op ℂ LocalOp) (δ : ℝ)
    (rev : Bool) (k : ℕ → ℝ) (θ : ℕ → Angle) :=
  applySymbol A (scale k) (select δ rev) (totalSeq h F k θ)

abbrev channelSet (h : LensData r p) := {z | plateau h z}

theorem channel_compact (h : LensData r p) : closure (channelSet h) ⊆ Metric.ball (0:ℂ) 4 := by
  refine (closure_minimal ?_ (show IsClosed (Metric.closedBall (0:ℂ) (1/2)) from Metric.isClosed_closedBall)).trans
    (Metric.closedBall_subset_ball (by norm_num))
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact compact_axis h hz

theorem raw_field (h : LensData r p) (o : Optics F A lee B) (d : Mesh N k)
    (θ : ℕ → Angle) :
    Moderate (scale k) (totalSeq h F k θ) ∧
    ∀ m, Weak insertTest (freeDifferential (scale k m)) (baseOp area coordinates (medium h))
      (totalSeq h F k θ m) 0 := by
  exact ⟨total_bound (medium h) (disk_margin h).1 (disk_margin h).2.1
    (P:=operators F k) d.pos d.upper (fun m => (o.free _ (d.large m)).2) θ,
    fun m => total_weak (medium h) (disk_margin h).1 (disk_margin h).2.1
      (d.pos m) (d.upper m) (o.free _ (d.large m)).2 o.normal o.fundamental
      (o.free _ (d.large m)).1 (θ m)⟩

theorem raw_quasi (h : LensData r p) (o : Optics F A lee B) (d : Mesh N k)
    (θ : ℕ → Angle) : Quasimode (medium h) (channelSet h) (scale k) (totalSeq h F k θ) := by
  obtain ⟨hm,hw⟩ := raw_field h o d θ
  refine ⟨hm,fun _ => 0,mod_const _ _,?_,hw⟩
  intro φ _ _ _ n
  exact ⟨0,Eventually.of_forall fun _ => by simp⟩

theorem projected_quasi (o : Optics F A lee B) (W : WeylLocal A) (d : Mesh N k)
    (s : Aperture h (select δ) rev c l) (θ : ℕ → Angle) :
    Quasimode (medium h) (channelSet h) (scale k) (directedSeq h F A δ rev k θ) ∧
    Rays h A (scale k) rev l (directedSeq h F A δ rev k θ) := by
  obtain ⟨hm,hd⟩ := projected_input (medium h) lee (disk_margin h).1 (disk_margin h).2.1
    d.pos d.upper (F:=operators F k) (fun m => (o.free _ (d.large m)).2) d.anti d.zero
    o.zero o.principle o.loc o.pseudo o.normal o.fundamental
    (fun m => (o.free _ (d.large m)).1) θ (select δ rev) s.regular s.compact
    (d:=north) (a:=-(1/4)) (b:=1/4) (w:=height h) s.cone
  exact ⟨⟨hm,W.zero_expansion (medium h) (channelSet h) (disk_margin h).1
    (plateau_open h) (channel_compact h) _ d.pos d.anti d.zero _ (raw_quasi h o d θ) _ s.regular
    s.compact (fun _ hz hc => select_brackets δ rev hz hc)⟩,hd⟩

theorem Source.free_field (S : Source h A (scale k) rev l i u)
    (o : Optics F A lee B) (d : Mesh N k) (hi : i ≠ j) (hi' : i ≠ j+1) :
    Quasimode (medium h) (corridor h j) (scale k) (fieldSeq h F k u) := by
  refine ⟨o.field_bound d h S.bound,u,S.bound,RapidOn.of_zero ?_,o.field_weak d h u⟩
  intro m
  exact (S.support m).mono fun _ hx hz => hx (corridor_free h hi hi' hz)

theorem Source.detector_gap (S : Source h A (scale k) rev (1-2*δ) i u)
    (o : Optics F A lee B) (W : WeylLocal A) (d : Mesh N k) (m : Margin h δ)
    (θ : ℕ → Angle) {x : ℂ × ℂ} (hz : x.1 ∈ port h i) (hi : i < 2^r)
    (hx : x ∈ WF A (scale k) u) :
    reverseP x ∉ WF A (scale k)
      (fun n => totalSeq h F k θ n - directedSeq h F A (wider δ) (!rev) k θ n) := by
  have hh := compact_axis h (tube_plateau h (port_tube h hi hz))
  obtain ⟨_,hc,hl⟩ := S.rays x hx (by linarith)
  have hp : ‖(reverseP x).2‖ ≤ 1 := by simpa [reverseP] using characteristic_size hc
  have hξ : 1-5*δ/2 ≤ orient (!rev) * (reverseP x).2.re := by
    rw [orient_not,reverseP,Complex.neg_re,neg_mul_neg,← east_eq]
    linarith [m.pos]
  have hdet := m.detector rev
  exact W.complement _ d.pos d.anti d.zero _ (raw_field h o d θ).1 _
    hdet.regular hdet.compact _ (show ‖(reverseP x).1‖ < 4 from by
      change ‖x.1‖ < 4;linarith) (detector_one m.pos rev hh hp hξ)

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
