import DirectRows41
import PhysicalCut41
import FinishCrossMain
import NextD1Critical
import HourCriticalPhysical
import HourCriticalFamily
import WFC1FinishRules
import WFC1FinishProducts
import WFC3FinishDetection
import HourCommon

noncomputable section
open Filter Set Helmholtz.Data Helmholtz.Instability
open scoped Topology
namespace Helmholtz.Critical.WFC0
variable {Y : Type*} [NormedAddCommGroup Y] {M : Model Y} {ε T : ℝ}


theorem compact_before_detection (F : Forward) (P : Twins M ε T → ℝ → Prop)
    (hfree : small M ε M.free ∧ rays M T M.free)
    (pair : ℕ → ℕ → Twins M ε T) (scale : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop atTop)
    (ready : ∀ i : ℕ, ∀ᶠ K : ℝ in atTop,
      let x := pair i ⌈K⌉₊
      let N := scale i K
      (FixedWindow gap (err F) x K N (r i) ∧ 2 ≤ r i ∧ r i ≤ N ∧ N^2 ≤ K^(1/(r i)^2 : ℝ)) ∧
      ‖M.contrast x.val.1‖ ≤ ε * (1/2 : ℝ)^i ∧ ‖M.contrast x.val.2‖ ≤ ε * (1/2 : ℝ)^i ∧
      P x N) :
    ∃ (x : ℝ → Twins M ε T) (N : ℝ → ℝ),
      M.free ∈ family x ∧ (∀ n ∈ family x, small M ε n ∧ rays M T n) ∧
      (∀ K, (x K).val.1 ∈ family x ∧ (x K).val.2 ∈ family x ∧
        M.conjugate (x K).val.1 ∧ M.conjugate (x K).val.2) ∧
      IsCompact (M.contrast '' family x) ∧
      Tendsto (fun K => M.contrast (x K).val.1) atTop (𝓝 0) ∧
      Tendsto (fun K => M.contrast (x K).val.2) atTop (𝓝 0) ∧
      CriticalRates gap (err F) x N ∧
      (∀ p θ β C : ℝ, 0 < p → 0 < θ → 0 < β → β < 1 → 0 ≤ C →
        (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
          energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (Icc (K^β) K) ^ θ + K^(-p)))) ∧
        (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
          energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (band K) ^ θ + K^(-p))))) ∧
      ∀ᶠ K in atTop, P (x K) (N K) := by
  obtain ⟨j, hj, hjfloor, h⟩ := choose_levels _ ready
  let x (K : ℝ) := pair (j K) ⌈K⌉₊
  let N (K : ℝ) := scale (j K) K
  have geom : Tendsto (fun K => ε * (1/2 : ℝ)^(j K)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hj
    simpa only [Function.comp_def, mul_zero] using ht.const_mul ε
  have conv (f : Twins M ε T → Y)
      (hf : ∀ᶠ K in atTop, ‖f (x K)‖ ≤ ε * (1/2 : ℝ)^(j K)) :
      Tendsto (fun K => f (x K)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [hf, geom.eventually (gt_mem_nhds hd)] with K hk hδ
    rw [dist_zero_right]
    exact hk.trans_lt hδ
  have h₁ := conv (fun p => M.contrast p.val.1) (h.mono (fun _ hx => hx.2.1))
  have h₂ := conv (fun p => M.contrast p.val.2) (h.mono (fun _ hx => hx.2.2.1))
  have compact₁ := compact_diagonal (fun i m => M.contrast (pair i m).val.1) j hjfloor 0 h₁
  have compact₂ := compact_diagonal (fun i m => M.contrast (pair i m).val.2) j hjfloor 0 h₂
  have cp : IsCompact (M.contrast '' family x) := by
    rw [family, image_insert_eq, M.free_zero, image_union, ← range_comp, ← range_comp]
    have union : ∀ A B : Set Y, insert (0 : Y) (A ∪ B) = insert 0 A ∪ insert 0 B := by
      intro A B
      ext z
      simp only [mem_insert_iff, mem_union]
      tauto
    rw [union]
    exact compact₁.union compact₂
  obtain ⟨hf, hs, hm⟩ := family_properties (x := x) hfree
  have rates : CriticalRates gap (err F) x N :=
    critical_limits (hr.comp hj) (h.mono (fun _ hx => hx.1))

  exact ⟨x,N,hf,hs,hm,cp,h₁,h₂,rates,fun _ _ _ _ hp ht hb hb' hC =>
    no_family_rate rates hp ht hb hb' hC,h.mono fun _ hq => hq.2.2.2⟩

end Helmholtz.Critical.WFC0
end

noncomputable section
open Filter Set Helmholtz.Data Helmholtz.Instability Helmholtz.Instability.Strip
open scoped Topology
namespace Helmholtz.Critical.WFC0


def UpperWindowFailure (ε : ℝ) (F : Forward) : Prop :=
  ∃ (x : ℝ → Pair ε) (N : ℝ → ℝ),
    actual.free ∈ family x ∧ (∀ n ∈ family x, small actual ε n ∧ rays actual 5 n) ∧
    (∀ K, (x K).val.1 ∈ family x ∧ (x K).val.2 ∈ family x ∧
      actual.conjugate (x K).val.1 ∧ actual.conjugate (x K).val.2) ∧
    IsCompact (actual.contrast '' family x) ∧
    Tendsto (fun K => actual.contrast (x K).val.1) atTop (𝓝 0) ∧
    Tendsto (fun K => actual.contrast (x K).val.2) atTop (𝓝 0) ∧
    CriticalRates gap (err F) x N ∧
    (∀ p θ β C : ℝ, 0 < p → 0 < θ → 0 < β → β < 1 → 0 ≤ C →
      (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
        energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (Icc (K^β) K) ^ θ + K^(-p)))) ∧
      (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
        energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (band K) ^ θ + K^(-p))))) ∧
    ∀ᶠ K in atTop, HalfBand (x K).val.1 (x K).val.2 (N K)

variable {ε : ℝ} (F : Forward)

theorem upper_window_failure (he : 0 < ε)
    (hw : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {P : ℕ} (h : LensData (q^2) P), Windows h F ε q) :
    UpperWindowFailure ε F := by
  let r (i : ℕ) : ℝ := ((i+2 : ℕ):ℝ)
  have hr : Tendsto r atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun i : ℕ => Nat.le_add_right i 2) tendsto_id)
  have levels (i : ℕ) : ∃ (p : ℕ → Pair ε) (N : ℝ → ℝ), ∀ᶠ K : ℝ in atTop,
      let x := p ⌈K⌉₊
      (FixedWindow gap (err F) x K (N K) (r i) ∧ 2 ≤ r i ∧ r i ≤ N K ∧
        (N K)^2 ≤ K^(1/(r i)^2 : ℝ)) ∧
      ‖actual.contrast x.val.1‖ ≤ ε*(1/2:ℝ)^i ∧ ‖actual.contrast x.val.2‖ ≤ ε*(1/2:ℝ)^i ∧
      HalfBand x.val.1 x.val.2 (N K) := by
    let η := min (ε/4) (ε*(1/2:ℝ)^i)
    obtain ⟨P,h,ht⟩ := tiny_samples ((i+2)^2) (by unfold η; positivity : 0 < η)
    have hq : 2 ≤ r i := by unfold r; push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) i)]
    obtain ⟨p,N,hN⟩ := critical_level h F he (min_le_left _ _) ht hq (hw _ hq h)
    have hη : η ≤ ε*(1/2:ℝ)^i := min_le_right _ _
    exact ⟨p,N,hN.mono fun _ hk => ⟨hk.1,hk.2.1.le.trans hη,hk.2.2.1.le.trans hη,hk.2.2.2⟩⟩
  choose p N hN using levels
  exact compact_before_detection F (fun x : Pair ε => HalfBand x.val.1 x.val.2)
    (free_ready he) p N r hr hN


end Helmholtz.Critical.WFC0
end

noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Strip
open Helmholtz.HourD
open Helmholtz.Instability.Patch.WFC1
open WFC1 WFC1.RigidStrip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2048


open Helmholtz.Data Helmholtz.Critical Helmholtz.Critical.WFC0
variable {A : Op ℂ LocalOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {H : Radial.Profile} {ν : Measure Triple}

variable {T : Forward} {ε : ℝ}

include lee in
theorem high_window_without_blocks (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)
    (hB : Hankel.Outgoing B) (c : ClassicalFacts H)
    (hj : BesselNormalization H) (ex : Source.ExteriorExpansion) (hs : Source.SameHankel B H)
    (ck : Source.CompactKernel) (gps : Source.PlaneEstimate)
    (pr : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (g : GreenTesting) (disk : OffWindow.DiskEstimates A)
    (law : Surface.AreaFormula ν) {U : SphereChart (Waves ν)} (harm : Surface.SpectralData U)
    (cal : Surface.StandardChart U)
    (he : 0 < ε) (hT : Acoustic.ForwardProblem {n | small actual ε n} T) :
    UpperWindowFailure ε T ∧ ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
  obtain ⟨ι,hι,⟨basis⟩⟩ := arc_basis
  letI : Countable ι := hι

  have pairing := weyl.uncut
  have rules := weyl.products
  have sr := disk.standard loc
  obtain ⟨wl,rt⟩ := Surface.complete_round w.sequences.2.2 pairing pr loc ps i g sr law
    harm cal
  have hb := Source.fill_same hs
  have hf := Source.fundamental c hb
  have hn := Source.normal_fill hs hj
  have hx := Source.outgoing_fill hB
  obtain ⟨F,hF⟩ := Source.family ck c hb (Source.monotone_volume c hb gps)
  have hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A :=
    fun _ hm => masked_of_uncut pairing hm
  have opt : Optics F A lee (Source.fill B) :=
    ⟨hw,w.sequences.2.2,pr,loc,ps,hx,hn,hf,hF,i,g,disk_gradient⟩

  have step : ProjectionSteps A (Source.fill B) lee U :=
    projections sr wl rt (pairing_of_uncut pairing)

  obtain ⟨hp,hd⟩ := pairing.model rules
  have ai := w.analytic hw hp hd hx hn hf hF
    (fun k hk => Source.law c ex hb (zero_lt_one.trans_le hk) (hF k hk).1)
  have hall : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {p : ℕ} (h : LensData (q^2) p), Windows h T ε q := by
    intro q _hq p h
    obtain ⟨δ,m⟩ := margin_exists h
    have inputs := projected_inputs opt step m
    have paths := WFC1.strip_of_inputs h F A (select δ) U lee
      (fun k hk => (hF k hk).2) inputs
    have pieces := WFC1.chart_from_realization h F A (select δ) U lee paths
    have window := WFC1.window_of_chart h F A (select δ) U (fun k hk => (hF k hk).2) pieces
    exact actual_windows basis lee ai hT q _hq h ⟨A,select δ,window⟩
  exact ⟨upper_window_failure T he hall,fun _ _ hp ht => assemble_fixed T he hp ht hall⟩

#print axioms compact_before_detection
#print axioms upper_window_failure
#print axioms high_window_without_blocks
end Helmholtz.Instability.P1HS.Cone
end

noncomputable section
open Filter Set Helmholtz.Data Helmholtz.Instability Helmholtz.Instability.Strip
open scoped Topology ContDiff
namespace Helmholtz.Critical.WFC0
open Helmholtz.HourD Helmholtz.Main
open Helmholtz.Instability.P1HS.Cone
open Helmholtz.Nontrapping.ShellGain Helmholtz.Nontrapping.ShellGain.Elliptic
set_option maxHeartbeats 3200000

variable {T : Forward} {η ε : ℝ} {H : Radial.Profile}

theorem detect_from_blocks (c : ClassicalFacts H)
    (hT : Acoustic.ForwardProblem {n | small actual η n} T)
    (b : Helmholtz.Main.RadialBlocks {n | small actual η n} T)
    (h : UpperWindowFailure η T) : Conclusion η T := by
  obtain ⟨x,N,hf,hs,hm,hc,h₁,h₂,ht,hbad,hband⟩ := h
  have cts := Band.critical_continuous c hT
  obtain ⟨a,u,C,N₀,ha,hau,hC,hblock⟩ :=
    Band.radial_detection (M:=actual) (ε:=η) (T:=5) b
      (fun p hp q hq => ((cts p hp).sub (cts q hq)).norm)
  have hn := ht.2.2.1
  refine ⟨x,N,hf,hs,hm,hc,h₁,h₂,ht,hbad,a,u,1/(4*C*Real.sqrt (3/2)),ha,hau,by positivity,?_⟩
  filter_upwards [hband,absorb hn C,hn.eventually (eventually_ge_atTop N₀),
    hn.eventually (eventually_gt_atTop 0)] with K hk hsmall hN hpos
  exact detect_lower_band hpos hC (norm_nonneg _) hsmall
    (hblock (x K) (x K).property.1.1 (x K).property.2.1 (N K) hN hk).2


open Helmholtz.Nontrapping.PhysicalPrior
theorem small_admissible {η : ℝ} (he : 0 < η) :
    Block41.Family {n | small actual η n} Block41.H52 := by
  let S := {n | small actual η n}
  have hb : ∀ u ∈ S, ∀ x, 1/2 ≤ u.n x ∧ u.n x ≤ 1 :=
    fun u hu x => ⟨(hu.2.2.1 x).1.le,(hu.2.2.1 x).2.1⟩
  have hesc : Escapes S := radial_escape (fun _ hu x => (hu.2.2.1 x).2.2)
  refine ⟨1/2,1,η,by norm_num,he.le,hb,?_,fun _ hu => (prior_h52 he.le).mp (Band.critical_prior hu)⟩
  intro m hm
  obtain ⟨hd,hr⟩ := (Helmholtz.Main.SectionTwo.closure_iff hb m).mp hm
  exact hesc m hd hr

theorem from_physical_rows (c : ClassicalFacts H) (p : Block41.Proposition41)
    (he : 0 < η) (hT : Acoustic.ForwardProblem {n | small actual η n} T)
    (h : UpperWindowFailure η T) : Conclusion η T := by
  have reg : ∀ n ∈ {n | small actual η n}, ContDiff ℝ 1 n.n := by
    intro n hn
    exact hn.1.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)
  obtain ⟨b,_⟩ := Block41.radial_data c hT reg
    (Block41.specialize p (Or.inr (small_admissible he)) T hT _ Block41.core_cut)
  exact detect_from_blocks c hT b h

#print axioms from_physical_rows
end Helmholtz.Critical.WFC0
end