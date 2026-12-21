import Native13

/-! main.tex 350–352. The moving cutoff uses the SAME fixed-order
windows. This does not assert a bound on the prescribed log² window. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Helmholtz.Instability.B8Moving

def cutoff (N : ℝ → ℝ) (K : ℝ) := max (N K ^ 2) (Real.log K ^ 2)

theorem log_sq_le_power {b : ℝ} (hb : 0 < b) :
    ∀ᶠ K : ℝ in atTop, Real.log K ^ 2 ≤ K ^ b := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (isLittleO_log_rpow_atTop (half_pos hb)).bound (show (0 : ℝ) < 1 by norm_num)]
    with K hk h
  have hp := zero_le_one.trans hk
  have hl := Real.log_nonneg hk
  have hu : Real.log K ≤ K ^ (b/2) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg
      (Real.rpow_nonneg hp (b/2)), one_mul] using h
  calc
    _ ≤ (K ^ (b/2)) ^ 2 := pow_le_pow_left₀ hl hu 2
    _ = _ := by rw [sq, ← Real.rpow_add (zero_lt_one.trans_le hk), add_halves]

theorem cutoff_growth (N : ℝ → ℝ) :
    Tendsto (fun K => cutoff N K / Real.log K) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with K hk
  exact (le_div_iff₀ (Real.log_pos hk)).2 (by
    rw [← sq]
    exact le_max_right _ _)

variable {X : Type*} {gap : X → ℝ} {err : X → ℝ → ℝ}
  {x : ℝ → X} {N r : ℝ → ℝ}

theorem moving_window (hr : Tendsto r atTop atTop)
    (ready : ∀ᶠ K in atTop, FixedWindow gap err (x K) K (N K) (r K) ∧
      2 ≤ r K ∧ r K ≤ N K ∧ N K ^ 2 ≤ K^(1/(r K)^2 : ℝ)) :
    CriticalRates gap err x N ∧
    (∀ b : ℝ, 0 < b → ∀ᶠ K in atTop, cutoff N K ≤ K^b) ∧
    (∀ D : ℝ, Tendsto (fun K => K^D * sSup (err (x K) '' Icc (cutoff N K) K))
      atTop (𝓝 0)) := by
  have hi : Tendsto (fun K => 1/(r K)^2) atTop (𝓝 0) := by
    simpa [one_div] using (hr.inv_tendsto_atTop.pow 2)
  have small (b : ℝ) (hb : 0 < b) : ∀ᶠ K in atTop, cutoff N K ≤ K^b := by
    filter_upwards [ready, eventually_ge_atTop (1 : ℝ), hi.eventually (gt_mem_nhds hb),
      log_sq_le_power hb] with K h hk hu hl
    change 1/(r K)^2 < b at hu
    exact max_le (h.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hk hu.le)) hl
  refine ⟨critical_limits hr ready, small, ?_⟩
  intro D
  have bounds : ∀ᶠ K in atTop, 0 ≤ sSup (err (x K) '' Icc (cutoff N K) K) ∧
      sSup (err (x K) '' Icc (cutoff N K) K) ≤ K^(-r K) := by
    filter_upwards [ready, small 1 one_pos] with K h hk
    rw [Real.rpow_one] at hk
    have hn : N K ^ 2 ≤ cutoff N K := le_max_left _ _
    have he : err (x K) K ∈ err (x K) '' Icc (cutoff N K) K :=
      ⟨K, ⟨hk, le_rfl⟩, rfl⟩
    have ub : ∀ y ∈ err (x K) '' Icc (cutoff N K) K, y ≤ K^(-r K) := by
      rintro _ ⟨k, hmem, rfl⟩
      exact h.1.bound k ⟨hn.trans hmem.1, hmem.2⟩
    exact ⟨(h.1.nonneg K ⟨hn.trans hk, le_rfl⟩).trans (le_csSup ⟨_, ub⟩ he),
      csSup_le ⟨_, he⟩ ub⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)) ?_ ?_
  · filter_upwards [bounds, eventually_ge_atTop (0 : ℝ)] with K h hk
    exact mul_nonneg (Real.rpow_nonneg hk _) h.1
  · filter_upwards [bounds, eventually_ge_atTop (1 : ℝ),
      hr.eventually (eventually_ge_atTop (D+1))] with K h hk hd
    have hp := zero_lt_one.trans_le hk
    refine (mul_le_mul_of_nonneg_left h.2 (Real.rpow_nonneg hp.le D)).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hk (by linarith)

#print axioms log_sq_le_power
#print axioms cutoff_growth
#print axioms moving_window
end Helmholtz.Instability.B8Moving
end

noncomputable section
open Filter Set Helmholtz.Data Helmholtz.Instability Helmholtz.Instability.Strip
open scoped Topology ContDiff
namespace Helmholtz.Critical.WFC0.B8Moving
set_option maxHeartbeats 4800000
variable {Y : Type*} [NormedAddCommGroup Y] {M : Model Y} {ε T : ℝ}

def adaptive (N : ℝ → ℝ) (K : ℝ) := max ((N K)^2) ((Real.log K)^2)

def AdaptiveRates {X : Type*} (e : X → ℝ → ℝ) (x : ℝ → X) (N : ℝ → ℝ) : Prop :=
  Tendsto (fun K => adaptive N K / Real.log K) atTop atTop ∧
  (∀ β : ℝ, 0 < β → ∀ᶠ K in atTop, adaptive N K ≤ K^β) ∧
  (∀ D : ℝ, 0 < D →
    Tendsto (fun K => K^D * maximum (e (x K)) (Icc (adaptive N K) K)) atTop (𝓝 0))

theorem adaptive_limits {X : Type*} {g : X → ℝ} {e : X → ℝ → ℝ}
    {x : ℝ → X} {N r : ℝ → ℝ} (hr : Tendsto r atTop atTop)
    (ready : ∀ᶠ K in atTop, FixedWindow g e (x K) K (N K) (r K) ∧
      2 ≤ r K ∧ r K ≤ N K ∧ N K ^ 2 ≤ K^(1/(r K)^2 : ℝ)) :
    AdaptiveRates e x N := by
  have rates := Helmholtz.Instability.B8Moving.moving_window hr ready
  exact ⟨Helmholtz.Instability.B8Moving.cutoff_growth N, rates.2.1, fun D _ => rates.2.2 D⟩

theorem after_compact_adaptive (F : Forward) (P : Twins M ε T → ℝ → Prop)
    (hfree : small M ε M.free ∧ rays M T M.free)
    (pair : ℕ → ℕ → Twins M ε T) (scale : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop atTop)
    (ready : ∀ i : ℕ, ∀ᶠ K : ℝ in atTop,
      let x := pair i ⌈K⌉₊
      let N := scale i K
      (FixedWindow gap (err F) x K N (r i) ∧ 2 ≤ r i ∧ r i ≤ N ∧ N^2 ≤ K^(1/(r i)^2 : ℝ)) ∧
      ‖M.contrast x.val.1‖ ≤ ε * (1/2 : ℝ)^i ∧ ‖M.contrast x.val.2‖ ≤ ε * (1/2 : ℝ)^i ∧
      P x N)
    (block : ∀ S : Set Medium, M.free ∈ S → (∀ n ∈ S, small M ε n ∧ rays M T n) →
      IsCompact (M.contrast '' S) → ∃ a b C N₀ : ℝ, 0 < a ∧ a < b ∧ 0 < C ∧
        ∀ x : Twins M ε T, x.val.1 ∈ S → x.val.2 ∈ S →
          ∀ N ≥ N₀, P x N → blockAt F a b C x N) :
    ∃ (x : ℝ → Twins M ε T) (N : ℝ → ℝ),
      M.free ∈ family x ∧ (∀ n ∈ family x, small M ε n ∧ rays M T n) ∧
      (∀ K, (x K).val.1 ∈ family x ∧ (x K).val.2 ∈ family x ∧
        M.conjugate (x K).val.1 ∧ M.conjugate (x K).val.2) ∧
      IsCompact (M.contrast '' family x) ∧
      Tendsto (fun K => M.contrast (x K).val.1) atTop (𝓝 0) ∧
      Tendsto (fun K => M.contrast (x K).val.2) atTop (𝓝 0) ∧
      CriticalRates gap (err F) x N ∧ AdaptiveRates (err F) x N ∧
      (∀ p θ β C : ℝ, 0 < p → 0 < θ → 0 < β → β < 1 → 0 ≤ C →
        (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
          energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (Icc (K^β) K) ^ θ + K^(-p)))) ∧
        (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
          energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (band K) ^ θ + K^(-p))))) ∧
      ∃ l u c : ℝ, 0 < l ∧ l < u ∧ 0 < c ∧ ∀ᶠ K in atTop,
        c * Real.sqrt (N K) * gap (x K) ≤
          maximum (err F (x K)) (Icc (l*N K) (u*N K)) := by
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
  obtain ⟨a,b,C,N₀,ha,hab,hc,hblock⟩ := block (family x) hf hs cp
  have hn := rates.2.2.1
  refine ⟨x,N,hf,hs,hm,cp,h₁,h₂,rates,adaptive_limits (g:=gap) (x:=x) (N:=N) (hr.comp hj) (h.mono (fun _ hx => hx.1)),fun _ _ _ _ hp ht hb hb' hC =>
    no_family_rate rates hp ht hb hb' hC,a,b,1/(4*C*Real.sqrt (3/2)),ha,hab,by positivity,?_⟩
  filter_upwards [h, absorb hn C, hn.eventually (eventually_ge_atTop N₀),
    hn.eventually (eventually_gt_atTop 0)] with K hk hsmall hN hpos
  exact detect_lower_band hpos hc (norm_nonneg _) hsmall
    (hblock (x K) (hm K).1 (hm K).2.1 (N K) hN hk.2.2.2).2

def AdaptiveConclusion (ε : ℝ) (F : Forward) : Prop :=
  ∃ (x : ℝ → Pair ε) (N : ℝ → ℝ),
    actual.free ∈ family x ∧ (∀ n ∈ family x, small actual ε n ∧ rays actual 5 n) ∧
    (∀ K, (x K).val.1 ∈ family x ∧ (x K).val.2 ∈ family x ∧
      actual.conjugate (x K).val.1 ∧ actual.conjugate (x K).val.2) ∧
    IsCompact (actual.contrast '' family x) ∧
    Tendsto (fun K => actual.contrast (x K).val.1) atTop (𝓝 0) ∧
    Tendsto (fun K => actual.contrast (x K).val.2) atTop (𝓝 0) ∧
    CriticalRates gap (err F) x N ∧ AdaptiveRates (err F) x N ∧
    (∀ p θ β C : ℝ, 0 < p → 0 < θ → 0 < β → β < 1 → 0 ≤ C →
      (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
        energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (Icc (K^β) K) ^ θ + K^(-p)))) ∧
      (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
        energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (band K) ^ θ + K^(-p))))) ∧
    ∃ l u c : ℝ, 0 < l ∧ l < u ∧ 0 < c ∧ ∀ᶠ K in atTop,
      c * Real.sqrt (N K) * gap (x K) ≤
        maximum (err F (x K)) (Icc (l*N K) (u*N K))

theorem assemble_adaptive (F : Forward) (he : 0 < ε)
    (hw : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {P : ℕ} (h : LensData (q^2) P), Windows h F ε q)
    (block : ∀ S : Set Medium, actual.free ∈ S → (∀ n ∈ S, small actual ε n ∧ rays actual 5 n) →
      IsCompact (actual.contrast '' S) → ∃ a b C N₀ : ℝ, 0 < a ∧ a < b ∧ 0 < C ∧
        ∀ x : Pair ε, x.val.1 ∈ S → x.val.2 ∈ S →
          ∀ N ≥ N₀, HalfBand x.val.1 x.val.2 N → blockAt F a b C x N) :
    AdaptiveConclusion ε F := by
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
  exact after_compact_adaptive F (fun x : Pair ε => HalfBand x.val.1 x.val.2)
    (free_ready he) p N r hr hN block

#print axioms adaptive_limits
#print axioms after_compact_adaptive
#print axioms assemble_adaptive


/-- Growth in the strict little-o sense, simultaneously for every positive power.
The upper edge of the detection band is below the moving cutoff. -/
theorem relative_cutoff {ε : ℝ} {F : Forward} {x : ℝ → Pair ε} {N : ℝ → ℝ}
    (h : AdaptiveRates (err F) x N) (hn : Tendsto N atTop atTop) (b : ℝ) :
    (∀ β : ℝ, 0 < β → Tendsto (fun K => adaptive N K / K^β) atTop (𝓝 0)) ∧
    ∀ᶠ K in atTop, b*N K < adaptive N K := by
  constructor
  · intro β hβ
    have hh := half_pos hβ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_neg_atTop hh) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hk
      exact div_nonneg ((sq_nonneg (N K)).trans (le_max_left _ _)) (Real.rpow_nonneg hk.le _)
    filter_upwards [h.2.1 (β/2) hh, eventually_gt_atTop (0 : ℝ)] with K hm hk
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hk β)).mpr
    rw [← Real.rpow_add hk, show -(β/2)+β = β/2 by ring]
    exact hm
  filter_upwards [hn.eventually (eventually_gt_atTop b), hn.eventually (eventually_gt_atTop 0)] with K hb hp
  exact (show b*N K < N K ^ 2 by rw [sq]; exact mul_lt_mul_of_pos_right hb hp).trans_le
    (le_max_left _ _)

/-- The diagonal is fixed before the block constants. We can take the block
for the entire admissible class, then restrict it to the chosen family. -/
theorem adaptive_of_rows {H : Radial.Profile} {ε : ℝ} {F : Forward}
    (c : HourD.ClassicalFacts H) (rows : Main.Block41.Proposition41)
    (he : 0 < ε) (hF : Acoustic.ForwardProblem {n | small actual ε n} F)
    (hw : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {P : ℕ} (h : LensData (q^2) P), Windows h F ε q) :
    AdaptiveConclusion ε F := by
  have reg : ∀ n ∈ {n | small actual ε n}, ContDiff ℝ 1 n.n := by
    intro n hn
    exact hn.1.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)
  obtain ⟨b,_⟩ := Main.Block41.radial_data c hF reg
    (Main.Block41.specialize rows (Or.inr (small_admissible he)) F hF _ Main.Block41.core_cut)
  have cts := Band.critical_continuous c hF
  obtain ⟨l,u,C,N₀,hl,hlu,hC,hblock⟩ :=
    Band.radial_detection (M:=actual) (ε:=ε) (T:=5) b
      (fun p hp q hq => ((cts p hp).sub (cts q hq)).norm)
  apply assemble_adaptive F he hw
  intro S _ hs _
  exact ⟨l,u,C,N₀,hl,hlu,hC,fun x hx hy => hblock x (hs _ hx).1 (hs _ hy).1⟩

theorem AdaptiveConclusion.ordinary {ε : ℝ} {F : Forward}
    (h : AdaptiveConclusion ε F) : Conclusion ε F := by
  obtain ⟨x,N,hf,hs,hm,hc,h₁,h₂,hr,_,hbad,hl⟩ := h
  exact ⟨x,N,hf,hs,hm,hc,h₁,h₂,hr,hbad,hl⟩

#print axioms relative_cutoff
#print axioms adaptive_of_rows
end Helmholtz.Critical.WFC0.B8Moving
end
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open _root_.Helmholtz.Instability.P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Strip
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
theorem lens_windows_b8 (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)
    (hB : Hankel.Outgoing B) (c : ClassicalFacts H)
    (hj : BesselNormalization H) (ex : Source.ExteriorExpansion) (hs : Source.SameHankel B H)
    (ck : Source.CompactKernel) (gps : Source.PlaneEstimate)
    (pr : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (g : GreenTesting) (disk : OffWindow.DiskEstimates A)
    (law : Surface.AreaFormula ν) {U : SphereChart (Waves ν)} (harm : Surface.SpectralData U)
    (cal : Surface.StandardChart U)
    (he : 0 < ε) (hT : Acoustic.ForwardProblem {n | small actual ε n} T) :
    ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {p : ℕ} (h : LensData (q^2) p), Windows h T ε q := by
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
  intro q _hq p h

  obtain ⟨δ,m⟩ := margin_exists h
  have inputs := projected_inputs opt step m
  have paths := WFC1.strip_of_inputs h F A (select δ) U lee
    (fun k hk => (hF k hk).2) inputs
  have pieces := WFC1.chart_from_realization h F A (select δ) U lee paths
  have window := WFC1.window_of_chart h F A (select δ) U (fun k hk => (hF k hk).2) pieces
  exact actual_windows basis lee ai hT q _hq h ⟨A,select δ,window⟩

#print axioms lens_windows_b8
end Helmholtz.Instability.P1HS.Cone
end

noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open _root_.Helmholtz.Instability.P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Strip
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

open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.PhysicalPrior
open Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (HankelProfile)

open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Trace (contrast lifted powerEnergy)
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Nontrapping.ShellGain.Annulus (Annular general)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open scoped ContDiff Topology
open Helmholtz.Main
include lee in
theorem adaptive_high_from_rows {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) (p : Fixed.Left Q) (z : Fixed.Composition Q)
    (f : Fixed.Functional Q) (t : Fixed.ScalarTaylor) (l : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP H) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (H 0) V) (poisson : HourD.B8.PoissonRegularity)
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)

    (pr : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (disk : OffWindow.DiskEstimates A)
    (law : Surface.AreaFormula ν) {U : SphereChart (Waves ν)} (harm : Surface.SpectralData U)
    (cal : Surface.StandardChart U)
    {F : Forward} (hF : Acoustic.ForwardProblem differentiableMedia F) :
    Helmholtz.Main.HighWindowFailure F ∧ ∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.AdaptiveConclusion ε F := by
  have p41 := Block41.Rows41.direct shortening tube composition c p z f t l speed lap spec hankel poisson
  suffices joint : ∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.AdaptiveConclusion ε F ∧
      Detection ε F ∧ (∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ F) from
    ⟨fun ε he => ⟨(joint ε he).1.ordinary,(joint ε he).2⟩, fun ε he => (joint ε he).1⟩
  intro ε he
  have hT : Acoustic.ForwardProblem {n | small actual ε n} F := by
    intro n hn
    have hr : ContDiff ℝ ∞ n.n := hn.1
    exact hF n (show n ∈ differentiableMedia from hr.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num))
  have hall := lens_windows_b8 lee w weyl HankelDecay.Horizontal.column_outgoing c
    (Source.BesselFlux.normalization c) (Source.exterior_proved c) (HankelDecay.Horizontal.column_same c)
    Source.compact_kernel_proved (Source.Multiplier.plane_of_green c)
    pr loc ps i ProbeEnergy.tested disk law harm cal he hT
  have result := Helmholtz.Critical.WFC0.B8Moving.adaptive_of_rows c p41 he hT hall
  exact ⟨result,result.ordinary.detection c hT,fun _ _ hp ht => assemble_fixed F he hp ht hall⟩

#print axioms adaptive_high_from_rows
end Helmholtz.Instability.P1HS.Cone
end
