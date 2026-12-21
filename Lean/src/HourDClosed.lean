import HourDGeometry
import CoFamilyAtScale

/-!
The diagonal argument for the closure in Lemma 2.2. Each limit coefficient
is approximated with its own tolerance. The approximation error still
tends to zero after the second extraction. This gives a compact family
containing all the signed regularizations at once, as used in §4.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.Data (Medium Plane)
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.WaveWindow.Control
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (FirstBound HolderGrad)
open Helmholtz.Paper.SmoothFamily (closed_family_at_scale)
open Helmholtz.Paper.SmoothRows (smoothAt)
namespace Helmholtz.HourD

variable {A : Set Medium} {a b B L M : ℝ}

theorem limits_closed (h : LimitCompact (media A) (limits A a b)) :
    LimitCompact (limits A a b) (limits A a b) := by
  intro f hf
  let r (i : ℕ) := 1/((i:ℝ)+1)
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hap (i : ℕ) : ∃ u ∈ A, NearBall u.n (f i) 3 (r i) := by
    obtain ⟨_,_,u,hu,hf⟩ := hf i
    obtain ⟨j,hj⟩ := (hf (r i) (by unfold r; positivity)).exists
    refine ⟨u j,hu j,?_⟩
    intro x _
    constructor
    · rw [abs_sub_comm]
      exact (hj x).1
    · rw [norm_sub_rev]
      exact (hj x).2
  choose u hu hp using hap
  obtain ⟨φ,hφ,m,hm,hf⟩ := h (fun i => (u i).n) (fun i => ⟨u i,hu i,rfl⟩)
  refine ⟨φ,hφ,m,hm,?_⟩
  intro ε hε
  filter_upwards [hf (ε/2) (half_pos hε),
    (ht.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hε))] with i hi he
  apply near_transitive hi
  intro x hx
  have hr : r (φ i) < ε/2 := he
  exact ⟨(hp (φ i) x hx).1.trans hr.le,(hp (φ i) x hx).2.trans hr.le⟩

theorem limits_include (hb : ∀ u ∈ A, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hd : ∀ u ∈ A, ContDiff ℝ 1 u.n) : media A ⊆ limits A a b := by
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨hd u hu,hb u hu,fun _ => u,fun _ => hu,?_⟩
  intro ε hε
  exact Eventually.of_forall fun i x => by simp [hε.le]

def jetCap (b L : ℝ) := max b (L*(3:ℝ)^(1/4:ℝ))

theorem limits_first (ha : 0 < a) (hL : 0 ≤ L)
    (hh : ∀ u ∈ A, ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ L*‖x-y‖^(1/4:ℝ))
    {m : Plane → ℝ} (hm : m ∈ limits A a b) :
    (FirstBound m (jetCap b L) ∧ flatOutside m 1) ∧ HolderGrad m L (1/4) := by
  obtain ⟨hd,hb,u,hu,ht⟩ := hm
  refine ⟨⟨⟨hd,?_,?_⟩,flat_limit ht⟩,?_⟩
  · intro x
    rw [abs_of_pos (ha.trans_le (hb x).1)]
    exact (hb x).2.trans (le_max_left _ _)
  · intro x
    exact le_of_tendsto (limit_derivative ht x).norm
      (Eventually.of_forall fun i =>
        (derivative_cap hL (hh _ (hu i)) x).trans (le_max_right _ _))
  · intro x y
    exact le_of_tendsto ((limit_derivative ht x).sub (limit_derivative ht y)).norm
      (Eventually.of_forall fun i => hh _ (hu i) x y)

def SmoothingFamily (A : Set Medium) (a b : ℝ) (μ : Measure Plane) : Prop :=
  ∃ (G : Set (Plane → ℝ)) (H : ℝ), 0 < H ∧ media A ⊆ limits A a b ∧ limits A a b ⊆ G ∧
    (∀ n ∈ limits A a b, ∀ h ∈ Ioc (0:ℝ) H, smoothAt μ n h ∈ G) ∧
    LimitCompact G G ∧ ∀ n ∈ G, Eligible (min a 1 / 2) n ∧ LocalThree n

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

theorem smoothing (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (ha : 0 < a)
    (hb : ∀ u ∈ A, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hL : 0 ≤ L) (hd : ∀ u ∈ A, ContDiff ℝ 1 u.n)
    (hh : ∀ u ∈ A, ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ L*‖x-y‖^(1/4:ℝ))
    (hp : ∀ m ∈ limits A a b, LocalPotential m) : SmoothingFamily A a b μ := by
  have hc := limits_closed (compact_limits ha hb hL hd hh)
  have hz (n) (hn : n ∈ limits A a b) :
      (FirstBound n (jetCap b L) ∧ flatOutside n 1) ∧ (∀ x, a ≤ n x) ∧ LocalPotential n :=
    ⟨(limits_first ha hL hh hn).1,fun x => (hn.2.1 x).1,hp n hn⟩
  obtain ⟨G,H,hH,hZ,hs,hc,hg⟩ := closed_family_at_scale hμ ha hc hz
  exact ⟨G,H,hH,limits_include hb hd,hZ,hs,hc,hg⟩

theorem smoothing_c11 (o : OpticalFacts) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (ha : 0 < a)
    (hb : ∀ u ∈ A, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ A, C11 M u) (hn : Escapes A) :
    SmoothingFamily A a b μ := by
  have hj (u) (hu : u ∈ A) := raw_lip hM (hp u hu)
  refine smoothing hμ ha hb (show 0 ≤ 6*M by positivity) (fun u hu => (hj u hu).1)
    (fun u hu => (hj u hu).holder hM (exterior u)) ?_
  rintro m ⟨hd,hb',u,hu,ht⟩
  have he : JetLip M m := JetLip.limit hd (fun i => hj _ (hu i)) ht
  exact o.local_potential ha hb' (flat_limit ht) he.metric hn hd hu ht

theorem smoothing_h52 (o : OpticalFacts) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (ha : 0 < a)
    (hb : ∀ u ∈ A, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hp : ∀ u ∈ A, Sobolev (5/2) M u) (hn : Escapes A) :
    SmoothingFamily A a b μ := by
  obtain ⟨L,hL,h⟩ := sobolev_jets o M
  refine smoothing hμ ha hb hL.le (fun u hu => (h u (hp u hu)).1)
    (fun u hu => (h u (hp u hu)).2) ?_
  rintro m ⟨hd,hb',u,hu,ht⟩
  have he := sobolev_limit hd.continuous (fun i x => (hb _ (hu i) x).2) ht
    (fun i => hp _ (hu i))
  exact o.local_potential ha hb' (flat_limit ht) he hn hd hu ht

#print axioms limits_closed
#print axioms smoothing_c11
#print axioms smoothing_h52
end Helmholtz.HourD
end
