import UnifiedData

/-! The quantifier order in Theorem 1.3. The compact family, its pairs,
both scales and the detecting frequency are selected before any
admissible choice of far-field representatives on that family. For the
corollary the choice of background is allowed to depend on p and θ. -/
noncomputable section
namespace Helmholtz.Main
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple.Diff.Regularization (Agrees differentiableMedia)
open Helmholtz.Critical Helmholtz.Critical.WFC0
open Helmholtz.Instability (CriticalRates windowError)
set_option maxHeartbeats 2200000

variable {F G : Forward} {ε p θ : ℝ} {H : Radial.Profile}

theorem Paper.family_error (P : Paper F) (he : 0 < ε) (x : ℝ → Pair ε)
    (g : ForwardProblem (family x) G) (K k : ℝ) (hk : 0 < k) :
    err F (x K) k = err G (x K) k := by
  obtain ⟨_,hr,hs⟩ := family_properties (x:=x) (free_ready he)
  have h : family x ⊆ differentiableMedia := by
    intro n hn
    have hd : ContDiff ℝ ∞ n.n := (hr n hn).1.1
    exact contDiff_infty.mp hd 1
  exact P.compare_readings (h (hs K).1) (h (hs K).2.1) g (hs K).1 g (hs K).2.1 hk

theorem Paper.family_maximum (P : Paper F) (he : 0 < ε) (x : ℝ → Pair ε)
    (g : ForwardProblem (family x) G) (K a b : ℝ) (ha : 0 < a) :
    maximum (err F (x K)) (Icc a b) = maximum (err G (x K)) (Icc a b) := by
  unfold maximum
  apply congrArg sSup
  ext y
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k,hk,(P.family_error he x g K k (ha.trans_le hk.1)).symm⟩
  rintro ⟨k,hk,rfl⟩
  exact ⟨k,hk,P.family_error he x g K k (ha.trans_le hk.1)⟩

/-- In (windowrate) the bad pair can be taken from the same sequence
at every sufficiently large K, even if the measurement locations are
chosen after seeing the two media. The threshold is uniform in the
set of locations and the forward representative. -/
def WindowObstruction (x : ℝ → Pair ε) :=
  ∀ p θ β C : ℝ, 0 < p → 0 < θ → 0 < β → β < 1 → 0 ≤ C →
    ∀ᶠ K : ℝ in atTop, ∀ I : Set ℝ, I.Nonempty → I ⊆ Icc (K^β) K →
      ∀ G : Forward, ForwardProblem (family x) G →
        C * (maximum (err G (x K)) I ^ θ + K^(-p)) < gap (x K)

theorem Paper.obstruction (P : Paper F) (he : 0 < ε) {x : ℝ → Pair ε}
    {N : ℝ → ℝ} (h : CriticalRates gap (err F) x N) : WindowObstruction x := by
  intro p θ β C hp ht hb hu hC
  have hg := (h.1 p hp).eventually (eventually_gt_atTop (2*C))
  have hw := (h.2.1 (p/θ) β (by positivity) hb hu).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0:ℝ),hg,hw,h.2.2.2.2 β hb hu]
    with K hk hgap hdata hband I hi hs G g
  change 2*C < K^p * gap (x K) at hgap
  change K^(p/θ) * windowError (err F) (x K) K β < 1 at hdata
  have sub : err G (x K) '' I ⊆ err F (x K) '' Icc (K^β) K := by
    rintro _ ⟨k,hk',rfl⟩
    exact ⟨k,hs hk',P.family_error he x g K k
      ((Real.rpow_pos_of_pos hk β).trans_le (hs hk').1)⟩
  have hn : 0 ≤ maximum (err G (x K)) I := by
    obtain ⟨k,hi'⟩ := hi
    have hm : 0 ≤ err G (x K) k := norm_nonneg _
    exact hm.trans (le_csSup (hband.1.mono sub) (mem_image_of_mem _ hi'))
  have hm : maximum (err G (x K)) I ≤ windowError (err F) (x K) K β :=
    csSup_le (hi.image _) (fun _ hz => le_csSup hband.1 (sub hz))
  have hs' := Real.rpow_nonneg hk.le (p/θ)
  have ha := (mul_le_mul_of_nonneg_left hm hs').trans hdata.le
  have hm' := Real.rpow_le_one (mul_nonneg hs' hn) ha ht.le
  rw [Real.mul_rpow hs' hn,← Real.rpow_mul hk.le,div_mul_cancel₀ _ ht.ne'] at hm'
  have hk' : K^p * K^(-p) = 1 := by
    rw [← Real.rpow_add hk,add_neg_cancel,Real.rpow_zero]
  apply lt_of_mul_lt_mul_left _ (Real.rpow_nonneg hk.le p)
  refine lt_of_le_of_lt ?_ hgap
  calc
    _ = C * (K^p * maximum (err G (x K)) I ^ θ + K^p * K^(-p)) := by ring
    _ ≤ C * (1+1) := mul_le_mul_of_nonneg_left (add_le_add hm' hk'.le) hC
    _ = _ := by ring

theorem WindowObstruction.dyadic {x : ℝ → Pair ε} (h : WindowObstruction x)
    {C : ℝ} (hp : 0 < p) (ht : 0 < θ) (hC : 0 ≤ C) :
    ∀ᶠ K : ℝ in atTop, ∀ G : Forward, ForwardProblem (family x) G →
      C * (maximum (err G (x K)) (Data.band K) ^ θ + K^(-p)) < gap (x K) := by
  filter_upwards [eventually_ge_atTop (4:ℝ),
    h p θ (1/2) C hp ht (by norm_num) (by norm_num) hC] with K hk hw
  have hl : K^(1/2:ℝ) ≤ K/2 := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith⟩
  exact hw (Data.band K) ⟨K,by linarith,le_rfl⟩ (fun _ hk => ⟨hl.trans hk.1,hk.2⟩)

/-- The detector attains the lower-window maximum, with a single
choice of k(K) independent of all high-frequency exponents. -/
theorem Paper.instability (P : Paper F) (c : ClassicalFacts H) (he : 0 < ε) :
    ∃ (x : ℝ → Pair ε) (N k : ℝ → ℝ) (a b d : ℝ),
      actual.free ∈ family x ∧
      (∀ n ∈ family x, small actual ε n ∧ rays actual 5 n) ∧
      (∀ K, (x K).val.1 ∈ family x ∧ (x K).val.2 ∈ family x ∧
        actual.conjugate (x K).val.1 ∧ actual.conjugate (x K).val.2) ∧
      IsCompact (actual.contrast '' family x) ∧
      Tendsto (fun K => actual.contrast (x K).val.1) atTop (𝓝 0) ∧
      Tendsto (fun K => actual.contrast (x K).val.2) atTop (𝓝 0) ∧
      (∀ p : ℝ, 0 < p → Tendsto (fun K : ℝ => K^p * gap (x K)) atTop atTop) ∧
      Tendsto N atTop atTop ∧ Tendsto (fun K => Real.log (N K) / Real.log K) atTop (𝓝 0) ∧
      0 < a ∧ a < b ∧ 0 < d ∧ Tendsto k atTop atTop ∧
      (∀ β : ℝ, 0 < β → ∀ᶠ K in atTop, k K < K^β) ∧
      WindowObstruction x ∧ ForwardProblem (family x) F ∧
      ∀ G : Forward, ForwardProblem (family x) G →
        (∀ D β : ℝ, 0 < D → 0 < β → β < 1 →
          Tendsto (fun K : ℝ => K^D * maximum (err G (x K)) (Icc (K^β) K)) atTop (𝓝 0)) ∧
        (∀ᶠ K in atTop, k K ∈ Icc (a*N K) (b*N K) ∧
          maximum (err G (x K)) (Icc (a*N K) (b*N K)) = err G (x K) (k K) ∧
          d * Real.sqrt (N K) * gap (x K) ≤ err G (x K) (k K)) := by
  obtain ⟨x,N,h₀,hr,hs,hc,h₁,h₂,ht,_,a,b,d,ha,hab,hd,hl⟩ := (P.critical ε he).1
  have hf : ForwardProblem {n | small actual ε n} F := by
    intro n hn
    have h : ContDiff ℝ ∞ n.n := hn.1
    exact P.physical n (show n ∈ differentiableMedia from contDiff_infty.mp h 1)
  obtain ⟨k,hk,hβ,hdet⟩ := select_detector c hf ht ha hab hl
  refine ⟨x,N,k,a,b,d,h₀,hr,hs,hc,h₁,h₂,ht.1,ht.2.2.1,ht.2.2.2.1,ha,hab,hd,hk,hβ,
    P.obstruction he ht,fun n hn => hf n (hr n hn).1,?_⟩
  intro G g
  constructor
  · intro D β hD hb hu
    refine (ht.2.1 D β hD hb hu).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with K hK
    exact congrArg (fun z : ℝ => K^D*z)
      (P.family_maximum he x g K (K^β) K (Real.rpow_pos_of_pos hK β))
  filter_upwards [hdet,ht.2.2.1.eventually (eventually_gt_atTop 0)] with K hm hN
  have hlo := mul_pos ha hN
  have heq := P.family_error he x g K (k K) (hlo.trans_le hm.1.1)
  exact ⟨hm.1,(P.family_maximum he x g K (a*N K) (b*N K) hlo).symm.trans
    (hm.2.1.trans heq),hm.2.2.trans_eq heq⟩

theorem Paper.fixed_background (P : Paper F) (he : 0 < ε) (hp : 0 < p) (ht : 0 < θ) :
    ∃ (n₀ : Medium) (x : ℝ → Pair ε), admissible actual ε 5 n₀ ∧
      (∀ j, Tendsto (fun K => max (cj j (x K).val.1 n₀) (cj j (x K).val.2 n₀))
        atTop (𝓝 0)) ∧
      ForwardProblem (family x) F ∧
      ∀ G : Forward, ForwardProblem (family x) G → ∀ β : ℝ, 0 < β → β < 1 →
        Tendsto (fun K : ℝ => gap (x K) /
          (maximum (err G (x K)) (Icc (K^β) K) ^ θ + K^(-p))) atTop atTop := by
  obtain ⟨n₀,h₀,x,hs,hd⟩ := (P.critical ε he).2.2 p θ hp ht
  refine ⟨n₀,x,h₀,hs,?_,?_⟩
  · intro n hn
    have h : ContDiff ℝ ∞ n.n := ((family_properties (x:=x) (free_ready he)).2.1 n hn).1.1
    exact P.physical n (show n ∈ differentiableMedia from contDiff_infty.mp h 1)
  intro G g β hb hu
  refine (hd β hb hu).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with K hK
  exact congrArg (fun z : ℝ => gap (x K) / (z ^ θ + K^(-p)))
    (P.family_maximum he x g K (K^β) K (Real.rpow_pos_of_pos hK β))

#print axioms Paper.obstruction
#print axioms WindowObstruction.dyadic
#print axioms Paper.instability
#print axioms Paper.fixed_background
end Helmholtz.Main
end
