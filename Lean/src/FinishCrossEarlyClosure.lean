import FinishADirect
import NextA2Cohort

/-! main.tex 174–181, 396–404, 422–443. Make the C¹ closure and the
scale interval explicit. All perturbations of one reference use the
same convex function. The constants in the cutoff estimates may depend
on the frequency floor, whereas the operators do not. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Real
open Helmholtz.Data (Medium Plane)
open Helmholtz.HourD
open Helmholtz.WaveWindow.Control (LimitCompact Eligible LocalThree local_three)
open Helmholtz.Concentration.Virial (compactC1 convergesC1 flatOutside C1Close)
open Helmholtz.Concentration.Shortening.Rounding.Coarse
  (MetricClass MetricFlow CompleteFlow Nontrapping LocalPotential ConvexBall)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Nontrapping.ShellGain.Arc
  (Cohort limits_cohort finite_centres common_small close_mono close_triangle)
open Helmholtz.Paper.SmoothFamily (full_near)
open Helmholtz.Paper.SmoothRows (smoothAt)
namespace Helmholtz.Main.SectionTwo

variable {S : Set Medium} {a b M R : ℝ} {Y : Radial.Profile}
    {G : Set (Plane → ℝ)} {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- The range condition in `limits` removes no C¹ limit of the class. -/
theorem closure_iff (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b) (m : Plane → ℝ) :
    m ∈ limits S a b ↔ ContDiff ℝ 1 m ∧
      ∃ v : ℕ → Medium, (∀ j, v j ∈ S) ∧ convergesC1 (fun j => (v j).n) m := by
  refine ⟨fun h => ⟨h.1,h.2.2⟩,?_⟩
  rintro ⟨hd,v,hv,ht⟩
  refine ⟨hd,?_,v,hv,ht⟩
  intro x
  exact ⟨ge_of_tendsto (limit_value ht x) (Eventually.of_forall fun i => (hb _ (hv i) x).1),
    le_of_tendsto (limit_value ht x) (Eventually.of_forall fun i => (hb _ (hv i) x).2)⟩

theorem compact_plane (hc : LimitCompact G G) (hf : ∀ m ∈ G, flatOutside m 1) :
    compactC1 G := by
  intro v hv
  obtain ⟨φ,hφ,m,hm,ht⟩ := hc v hv
  refine ⟨m,hm,φ,hφ,?_⟩
  intro ε hε
  filter_upwards [ht ε hε] with i hi x
  have hx := full_near hε (hf _ (hv (φ i))) (hf _ hm) hi x
  rw [Real.dist_eq,dist_eq_norm] at hx
  exact hx

/-- The alternative is even allowed to vary with the medium. A cofinal
Lipschitz subsequence suffices, otherwise the whole tail is Sobolev. -/
theorem class_on_closure (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u)
    {m : Plane → ℝ} (hm : m ∈ limits S a b) : MetricClass m M := by
  classical
  obtain ⟨hd,_,v,hv,ht⟩ := hm
  by_cases h : ∀ j : ℕ, ∃ i, j ≤ i ∧ C11 M (v i)
  · choose σ hσ hc using h
    have htop : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
    have hs : convergesC1 (fun i => (v (σ i)).n) m :=
      fun ε hε => htop.eventually (ht ε hε)
    exact (JetLip.limit hd (fun i => raw_lip hM (hc i)) hs).metric
  push_neg at h
  obtain ⟨j,hj⟩ := h
  let σ := fun i : ℕ => j+i
  have hσ (i) : i ≤ σ i := Nat.le_add_left i j
  have htop : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  have hs : convergesC1 (fun i => (v (σ i)).n) m :=
    fun ε hε => htop.eventually (ht ε hε)
  exact sobolev_limit (v:=fun i => v (σ i)) hd.continuous
    (fun i x => (hb _ (hv (σ i)) x).2) hs
    (fun i => (hp _ (hv (σ i))).resolve_left (hj _ (Nat.le_add_right j i)))

theorem joint_modulus (o : CoreOptics) (hM : 0 ≤ M)
    (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ u ∈ S, ContDiff ℝ 1 u.n) ∧
      ∀ u ∈ S, ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ L*‖x-y‖^(1/4:ℝ) := by
  obtain ⟨L,hL,h⟩ := sobolev_jets o.expand M
  refine ⟨max (6*M) L,hL.le.trans (le_max_right _ _),?_,?_⟩
  · intro u hu
    exact (hp u hu).elim (fun hl => (raw_lip hM hl).1) (fun hs => (h u hs).1)
  intro u hu x y
  have hn := Real.rpow_nonneg (norm_nonneg (x-y)) (1/4:ℝ)
  rcases hp u hu with hl|hs
  · exact ((raw_lip hM hl).holder hM (exterior u) x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  exact ((h u hs).2 x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)

/-- Lemma 2.1 with no nontrapping hypothesis in the well-posedness
part. Compactness here is for uniform convergence of both jets on ℝ². -/
theorem lemma_2_1_family (o : CoreOptics) (ha : 0 < a)
    (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u) :
    media S ⊆ limits S a b ∧ compactC1 (limits S a b) ∧
      ∀ m ∈ limits S a b, MetricFlow m ∧ CompleteFlow m ∧ (Nontrapping m → LocalPotential m) := by
  obtain ⟨L,hL,hd,hh⟩ := joint_modulus o hM hp
  have hf : ∀ m ∈ limits S a b, flatOutside m 1 := by
    rintro _ ⟨_,_,_,_,ht⟩
    exact flat_limit ht
  refine ⟨limits_include hb hd,compact_plane (limits_closed (compact_limits ha hb hL hd hh)) hf,?_⟩
  intro m hm
  exact flow o ha (fun x => (hm.2.1 x).1) (fun x => (hm.2.1 x).2)
    (hf m hm) (class_on_closure hb hM hp hm)

theorem potentials (o : CoreOptics) (ha : 0 < a)
    (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u) (he : Escapes S) :
    ∀ m ∈ limits S a b, LocalPotential m := by
  intro m hm
  exact ((lemma_2_1_family o ha hb hM hp).2.2 m hm).2.2 (he m hm.1 hm.2.2)

/-- main.tex 422–425. The index is chosen before the smoothing scale
and the same lower Hessian bound holds throughout the finite cover. -/
theorem finite_potentials {D A : ℝ} (hc : Cohort S G a D A)
    (hv : ∀ m ∈ G, LocalPotential m) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hR : 1 < R) :
    ∃ (N : ℕ) (f : Fin N → Plane → ℝ) (c H : ℝ), 0 < c ∧ 0 < H ∧
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
      ∀ m ∈ G, ∃ i, ConvexBall m (f i) R c ∧
        ∀ h ∈ Ioc (0:ℝ) H, ConvexBall (smoothAt μ m h) (f i) R c := by
  classical
  choose f r d h using fun m : G => hv m.val m.property R hR
  have hr (m : G) : 0 < r m := (h m).2.2.1
  have hd (m : G) : 0 < d m := (h m).2.2.2.1
  obtain ⟨N,w,hw⟩ := finite_centres hc.compact (fun m hm => (hc.first m hm).cd)
    hc.exterior r hr
  obtain ⟨δ,hδ,hδ'⟩ := common_small (fun i => r (w i)) (fun i => hr (w i))
  obtain ⟨c,hc',hc''⟩ := common_small (fun i => d (w i)) (fun i => hd (w i))
  let ε := min (δ/2) (a/2)
  have ha := hc.lower
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨H,hH,hs⟩ := hc.uniform hμ hε
  refine ⟨N,fun i => f (w i),c,H,hc',hH,fun i => ⟨(h (w i)).1,(h (w i)).2.1⟩,?_⟩
  intro m hm
  obtain ⟨i,hi⟩ := hw m hm
  have ht (n : Plane → ℝ) (hn : C1Close n m ε) : ConvexBall n (f (w i)) R c := by
    have ht' : C1Close n (w i).val (r (w i)) := close_mono (close_triangle hn hi)
      (by linarith [show ε ≤ δ/2 from min_le_left _ _,hδ' i,hr (w i)])
    have hh := (h (w i)).2.2.2.2 n (fun x _ => ht' x)
    intro x hx y
    have hp : 0 ≤ n x := by
      linarith [(abs_le.mp (hn x).1).1,hc.floor m hm x,show ε ≤ a/2 from min_le_right _ _]
    exact (mul_le_mul_of_nonneg_right (hc'' i) (mul_nonneg hp (sq_nonneg _))).trans
      (hh x hx y)
  refine ⟨i,ht m (fun x => by simp [hε.le]),?_⟩
  exact fun h hh => ht _ (hs h hh.1 hh.2 m hm)

/-- The concrete family from the paragraph preceding Lemma 2.2. -/
def enlarged (G : Set (Plane → ℝ)) (μ : Measure Plane) (H : ℝ) : Set (Plane → ℝ) :=
  G ∪ {n | ∃ m ∈ G, ∃ h ∈ Ioc (0:ℝ) H, smoothAt μ m h = n}

def AllCuts (G : Set (Plane → ℝ)) : Prop :=
  ∀ L : ℝ, 3/2 < L → ∃ D : Operators, PhysicalCuts D G L ∧
    ∀ k₀ : ℝ, 0 < k₀ → ∃ C : ℝ, 0 < C ∧ BoundedCuts D G L k₀ C

theorem cuts_subset (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (ha : 0 < a) (hg : ∀ m ∈ G, Eligible a m ∧ LocalThree m)
    (hc : LimitCompact G G) {Z : Set (Plane → ℝ)} (hz : Z ⊆ G) : AllCuts Z := by
  intro L hL
  obtain ⟨D,hD⟩ := choose_cuts c ha hL (fun m hm => (hg m hm).1)
  have hZ : PhysicalCuts D Z L :=
    ⟨fun m hm => hD.inverse m (hz hm),fun m hm => hD.total m (hz hm),
     fun m hm => hD.angular m (hz hm),fun m hm => hD.cut m (hz hm)⟩
  refine ⟨D,hZ,?_⟩
  intro k₀ hk
  obtain ⟨C,hC⟩ := bounds_for_cuts c hj ha hL hg hc hD hk
  have hp : 0 < C+1 := by linarith [hC.nonneg]
  have hu : C ≤ C+1 := by linarith
  refine ⟨C+1,hp,hp.le,?_,?_,fun m hm => hC.jump m (hz hm),
    fun m hm => hC.restriction m (hz hm)⟩
  · intro m hm k hl
    exact (hC.resolvent m (hz hm) k hl).trans (div_le_div_of_nonneg_right hu (hk.trans_le hl).le)
  intro m hm k hl
  exact (hC.synthesis m (hz hm) k hl).trans (div_le_div_of_nonneg_right hu (Real.sqrt_nonneg _))

/-- Lemma 2.2. A single scale works for every pair of observation and
source disks and every positive frequency floor. -/
theorem lemma_2_2_family (o : CoreOptics) (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (ha : 0 < a)
    (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u) (he : Escapes S) :
    media S ⊆ limits S a b ∧ Geometry S ∧
    (∀ R : ℝ, 1 < R → ∃ (N : ℕ) (f : Fin N → Plane → ℝ) (c H : ℝ),
      0 < c ∧ 0 < H ∧ (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
      ∀ m ∈ limits S a b, ∃ i, ConvexBall m (f i) R c ∧
        ∀ h ∈ Ioc (0:ℝ) H, ConvexBall (smoothAt μ m h) (f i) R c) ∧
    ∃ H : ℝ, 0 < H ∧ AllCuts (enlarged (limits S a b) μ H) := by
  obtain ⟨L,hL,hd,hh⟩ := joint_modulus o hM hp
  have hv := potentials o ha hb hM hp he
  have hco := limits_cohort ha hb hL hd hh
  obtain ⟨G,H,hH,hi,hZ,hs,hc,hg⟩ := smoothing hμ ha hb hL hd hh hv
  refine ⟨hi,from_limits ha hb hL hd hh (fun m hm => local_three (hv m hm)),
    fun _ hR => finite_potentials hco hv hμ hR,H,hH,
    cuts_subset c hj (show 0 < min a 1 / 2 by positivity) hg hc ?_⟩
  rintro n (hn|⟨m,hm,h,h',rfl⟩)
  · exact hZ hn
  exact hs m hm h h'

#print axioms lemma_2_1_family
#print axioms finite_potentials
#print axioms lemma_2_2_family
#print axioms closure_iff
#print axioms compact_plane
#print axioms class_on_closure
#print axioms joint_modulus
#print axioms potentials
#print axioms cuts_subset
end Helmholtz.Main.SectionTwo
end
