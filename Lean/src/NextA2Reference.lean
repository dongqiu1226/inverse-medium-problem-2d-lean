import NextA2Cohort
import NextA3Pad

/-! Local reference windows for the finite cover. The escape function
is chosen for the unregularized limit. Its rise, the support aperture,
and the C¹ neighborhood may all be different at different limits. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set Filter
open Helmholtz.Concentration.Virial (flatOutside)
open Helmholtz.Concentration.Shortening.Rounding (Positive TwiceAt)
open Helmholtz.Concentration.Shortening.Rounding.Coarse
  (CompleteFlow LocalPotential NearBall MetricClass Bounds lemma_2_1)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (sampledEnergy)
open Helmholtz.Data (Medium)
open Helmholtz.HourD (OpticalFacts Escapes limits flat_limit)
open scoped ContDiff

variable {S : Set Medium} {G : Set Coeff} {a b D A ρ τ T d s γ : ℝ}
    {m f : Coeff}

def Dynamics (m : Coeff) := CompleteFlow m ∧ LocalPotential m

theorem limit_dynamics (o : OpticalFacts) (ha : 0 < a) (he : Escapes S)
    (hm : m ∈ limits S a b) {M : ℝ} (hM : MetricClass m M) : Dynamics m := by
  obtain ⟨hd,hb,u,hu,ht⟩ := hm
  obtain ⟨_,hf,hp⟩ := lemma_2_1 o.peano o.shortening o.tube o.inversion o.plancherel
    o.partialFourier o.derivative o.convolution o.mollifier o.embedding.single o.composition
    ha (fun x => (hb x).1) (fun x => (hb x).2) (flat_limit ht) hM
  exact ⟨hf,hp (he m hd ⟨u,hu,ht⟩)⟩

theorem potential (hp : LocalPotential m) (hr : 1 < ρ) (ha : 0 < a)
    (hm : ∀ x, a ≤ m x) :
    ∃ (f : Coeff) (c : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      0 < c ∧ ∀ x, ‖x‖ ≤ ρ → Positive m f c x := by
  obtain ⟨f,ε,c,hf,hk,he,hc,hw⟩ := hp ρ hr
  have hn : NearBall m m ρ ε := fun _ _ => by
    constructor <;> simp [he.le]
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  refine ⟨f,c*a,hf,hk,by positivity,?_⟩
  intro x hx
  refine ⟨⟨Eventually.of_forall (hf.differentiable (by simp)),hd.differentiable
    (by simp) x⟩,?_⟩
  intro y
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm x)
    (sq_nonneg _)) hc.le).trans (hw m hn x hx y)

theorem Cohort.bounds (H : Cohort S G a D A) (hm : m ∈ G) :
    Bounds m (max D (1/a)) :=
  ⟨H.cap.trans (le_max_left _ _),fun x => H.lower.trans_le (H.floor m hm x),
    fun x => (le_abs_self _).trans (((H.first m hm).bound x).trans (le_max_left _ _)),
    fun x => (one_div_le_one_div_of_le H.lower (H.floor m hm x)).trans (le_max_right _ _),
    fun x => ((H.first m hm).grad x).trans (le_max_left _ _)⟩

theorem Cohort.window (H : Cohort S G a D A) (hm : m ∈ G) (hd : Dynamics m)
    (hr : 2 ≤ ρ) (ht : 0 < τ) (T : ℝ) :
    ∃ (f : Coeff) (d γ s : ℝ), Continuous f ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x) ∧
      Late.Window m f seedSet ρ τ T d γ s := by
  obtain ⟨f,c,hf,_,hc,hp⟩ := potential hd.2 (by linarith : 1 < ρ) H.lower (H.floor m hm)
  have hflat : flatOutside m ρ := fun x hx =>
    H.exterior m hm x (lt_trans (by linarith : 1 < ρ) hx)
  have hu (x : Plane) : m x ∈ Icc a D :=
    ⟨H.floor m hm x,(le_abs_self _).trans ((H.first m hm).bound x)⟩
  have hD := zero_lt_one.trans_le H.cap
  obtain ⟨d,s,hw⟩ := Late.window hd.1 (H.first m hm).cd (H.bounds hm) hflat
    seed_compact (seed_energy H.lower hu) (by positivity) hc hp hf.continuous ht T
  exact ⟨f,d,_,s,hf.continuous,⟨c,hc,hp⟩,hw⟩

/-- Extra requirements on a fixed reference medium may be imposed
after the long-branch window has been selected. The neighborhood and
the momentum support size are independent variables. -/
abbrev Requirement := Coeff → ℝ → ℝ → ℝ → Prop

structure Reference (ρ τ T : ℝ) (R : Requirement) (m : Coeff) where
  gauge : Coeff
  d : ℝ
  gap : ℝ
  size : ℝ
  radius : ℝ
  flow : CompleteFlow m
  positive : ∃ c : ℝ, 0 < c ∧ ∀ x : Plane, ‖x‖ ≤ ρ → Positive m gauge c x
  cont : Continuous gauge
  win : Late.Window m gauge seedSet ρ τ T d gap size
  small : 0 < radius
  within : radius ≤ d
  unit : radius ≤ 1
  extra : R m d size radius

variable {R : Requirement}

theorem Cohort.references (H : Cohort S G a D A) (geo : ∀ m ∈ G, Dynamics m)
    (hr : 2 ≤ ρ) (ht : 0 < τ)
    (ready : ∀ m ∈ G, ∀ f d γ s, Late.Window m f seedSet ρ τ T d γ s →
      (∃ c : ℝ, 0 < c ∧ ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x) →
      ∃ q ε : ℝ, 0 < q ∧ q ≤ s ∧ 0 < ε ∧ ε ≤ d ∧ ε ≤ 1 ∧ R m d q ε) :
    ∀ m ∈ G, Nonempty (Reference ρ τ T R m) := by
  intro m hm
  obtain ⟨f,d,γ,s,hf,hpos,hw⟩ := H.window hm (geo m hm) hr ht T
  obtain ⟨q,ε,hq,hqs,he,hed,heu,hR⟩ := ready m hm f d γ s hw hpos
  exact ⟨⟨f,d,γ,q,ε,(geo m hm).1,hpos,hf,hw.shrink hq hqs,he,hed,heu,hR⟩⟩

structure Centres (G : Set Coeff) (ρ τ T : ℝ) (R : Requirement) (M : ℕ) where
  w : Fin M → Coeff
  mem : ∀ j, w j ∈ G
  item : ∀ j, Reference ρ τ T R (w j)
  cover : ∀ m ∈ G, ∃ j, Helmholtz.Concentration.Virial.C1Close m (w j) ((item j).radius/4)

theorem Cohort.select (H : Cohort S G a D A)
    (h : ∀ m ∈ G, Nonempty (Reference ρ τ T R m)) :
    ∃ M : ℕ, Nonempty (Centres G ρ τ T R M) := by
  classical
  let b := fun m : G => Classical.choice (h m.val m.property)
  obtain ⟨M,w,hw⟩ := finite_centres H.compact (fun m hm => (H.first m hm).cd) H.exterior
    (fun m => (b m).radius) (fun m => (b m).small)
  exact ⟨M,⟨⟨fun j => (w j).val,fun j => (w j).property,fun j => b (w j),hw⟩⟩⟩

end Helmholtz.Nontrapping.ShellGain.Arc
end
