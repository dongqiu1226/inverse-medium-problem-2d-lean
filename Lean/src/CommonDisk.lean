import UnweightPlane
import Helmholtz.ContinuationPair
import Helmholtz.InteriorGraph

/-!
Lines 615–623, 689–701. Transfer the common free equation to one fixed
space of local H² representatives. Global extensions with identical disk
restrictions differ by the kernel of the disk evaluation. The canonical
representative is chosen by subtracting its projection on that kernel.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate
open Helmholtz.WaveWindow.FirstWave Helmholtz.WaveWindow.FirstWave.PlanarTests
open Helmholtz.Nontrapping Helmholtz.Continuation.Original.Sobolev

namespace Helmholtz.WaveWindow.FirstWave.CommonDisk

def ball (r : ℝ) := Metric.ball (0 : Point) r

theorem mem_ball {x : Point} {r : ℝ} : x ∈ ball r ↔ ‖x‖ < r := by
  simp [ball, Metric.mem_ball]

theorem local_mem {f : Field} (hf : Continuous f) (r : ℝ) :
    MemLp ((ball r).indicator f) 2 volume := by
  have hs : MeasurableSet (ball r) := measurableSet_ball
  have hi : Integrable ((ball r).indicator f) :=
    (integrable_indicator_iff hs).mpr
      ((hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point) r)).mono_set
        Metric.ball_subset_closedBall)
  have hs' : Continuous (fun x => ‖f x‖ ^ 2) := hf.norm.pow 2
  have h₂ : Integrable ((ball r).indicator (fun x => ‖f x‖ ^ 2)) :=
    (integrable_indicator_iff hs).mpr
      ((hs'.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point) r)).mono_set
        Metric.ball_subset_closedBall)
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
  apply h₂.congr
  filter_upwards with x
  by_cases h : x ∈ ball r <;> simp [h]

def onBall (r : ℝ) (f : Field) (hf : Continuous f) : Space := (local_mem hf r).toLp _

theorem ball_ae (r : ℝ) (f : Field) (hf : Continuous f) :
    (fun x => onBall r f hf x) =ᵐ[volume] (ball r).indicator f :=
  (local_mem hf r).coeFn_toLp

def volumeFactor (r : ℝ) := ‖onBall r (fun _ => 1) continuous_const‖

theorem ball_norm {r C : ℝ} {f : Field} (hf : Continuous f) (hC : 0 ≤ C)
    (bound : ∀ x ∈ ball r, ‖f x‖ ≤ C) :
    ‖onBall r f hf‖ ≤ C * volumeFactor r := by
  let a := onBall r (fun _ => 1) continuous_const
  calc
    _ ≤ ‖(C : ℂ) • a‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [ball_ae r f hf, Lp.coeFn_smul (C : ℂ) a,
        ball_ae r (fun _ => 1) continuous_const] with x hx hs h₁
      change a x = _ at h₁
      rw [hx, hs, Pi.smul_apply, h₁, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hC]
      by_cases h : x ∈ ball r
      · simpa [h] using bound x h
      · simp [h]
    _ = _ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] <;> rfl

def mask := (ball 1).indicator (fun _ => (1:ℝ))

theorem mask_meas : Measurable mask :=
  measurable_const.indicator (show MeasurableSet (ball 1) from measurableSet_ball)

theorem mask_le (x : Point) : |mask x| ≤ 1 := by
  by_cases h : x ∈ ball 1 <;> simp [mask, h]

def restrictDisk := mult mask_meas mask_le

theorem restrict_ae (u : Space) :
    (fun x => restrictDisk u x) =ᵐ[volume] (ball 1).indicator (fun x => u x) := by
  filter_upwards [mult_ae mask_meas mask_le u] with x h
  change restrictDisk u x = _ at h
  rw [h]
  by_cases hx : x ∈ ball 1 <;> simp [mask, multField, hx]

def field (v : Coeff) (x : Point) := realise v (chart x)

theorem field_cont (v : Coeff) : Continuous (field v) :=
  (realise_continuous v).comp chart.continuous

def evalLinear : Coeff →ₗ[ℂ] Space := by
  refine realizeLinear (fun v => (ball 1).indicator (field v))
    (fun v => local_mem (field_cont v) 1) ?_ ?_
  · intro u v
    filter_upwards with x
    by_cases hx : x ∈ ball 1 <;> simp [hx, field, realise_add]
  · intro c u
    filter_upwards with x
    by_cases hx : x ∈ ball 1 <;> simp [hx, field, realise_smul, smul_eq_mul]

theorem eval_bound (u : Coeff) :
    ‖evalLinear u‖ ≤ (capCost * volumeFactor 1) * ‖u‖ := by
  have hc : 0 ≤ capCost := Real.sqrt_nonneg _
  have h := ball_norm (r := 1) (field_cont u) (mul_nonneg hc (norm_nonneg u))
    (fun x _ => realise_bound u (chart x))
  change ‖onBall 1 (field u) (field_cont u)‖ ≤ _
  exact h.trans_eq (by ring)

def diskEval : Coeff →L[ℂ] Space := evalLinear.mkContinuous _ eval_bound

theorem eval_ae (v : Coeff) :
    (fun x => diskEval v x) =ᵐ[volume] (ball 1).indicator (field v) :=
  (local_mem (field_cont v) 1).coeFn_toLp

theorem agrees_iff {v : Coeff} {x : Space} :
    diskEval v = restrictDisk x ↔ ∀ᵐ p : Point, p ∈ ball 1 → field v p = x p := by
  constructor
  · intro he
    filter_upwards [eval_ae v, restrict_ae x] with p hp hq
    intro h
    rw [he, hq] at hp
    simpa [h] using hp.symm
  · intro he
    apply Lp.ext
    filter_upwards [eval_ae v, restrict_ae x, he] with p hp hq hg
    rw [hp, hq]
    by_cases h : p ∈ ball 1
    · simp [h, hg h]
    · simp [h]

def vanish := LinearMap.ker diskEval.toLinearMap

local instance completeVanish : CompleteSpace vanish := by
  have hc : IsClosed (vanish : Set Coeff) := isClosed_eq diskEval.continuous continuous_const
  exact completeSpace_coe_iff_isComplete.mpr hc.isComplete

def projection : Coeff →L[ℂ] vanish := vanish.orthogonalProjectionOnto
def chosen := LinearMap.ker projection.toLinearMap

local instance completeChosen : CompleteSpace chosen := by
  have hc : IsClosed (chosen : Set Coeff) := isClosed_eq projection.continuous continuous_const
  exact completeSpace_coe_iff_isComplete.mpr hc.isComplete

def inclusion := diskEval.comp chosen.subtypeL

theorem projection_identity (v : vanish) : projection v.val = v :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v

theorem inclusion_injective : Function.Injective inclusion := by
  intro v w he
  have h₁ : diskEval (v.val - w.val) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr he
  have h₂ : projection (v.val - w.val) = 0 := by
    rw [map_sub, show projection v.val = 0 from v.property,
      show projection w.val = 0 from w.property, sub_self]
  let q : vanish := ⟨v.val - w.val, h₁⟩
  have hq : q = 0 := (projection_identity q).symm.trans h₂
  exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hq))

theorem choose_extension (v : Coeff) : ∃ w : chosen, inclusion w = diskEval v := by
  have hm : projection (v - (projection v).val) = 0 := by
    rw [map_sub, projection_identity, sub_self]
  refine ⟨⟨v - (projection v).val, hm⟩, ?_⟩
  change diskEval (v - (projection v).val) = _
  rw [map_sub, show diskEval (projection v).val = 0 from (projection v).property, sub_zero]

/-- Open local regularity task. The hypothesis contains no constant, no
medium, no spectral parameter and no choice of a linear extension. -/
def LocalH2 : Prop :=
  ∀ x y : Space, weakMap lap x = weakMap plain y →
    ∃ f : ℂ → ℂ, MemLp (weighted f) 2 volume ∧
      ∀ᵐ p : Point, p ∈ ball 1 → inverseField f (chart p) = x p

/-- C. A *single* bounded lifting of the free graph. Its construction
does not require uniqueness of global H² extensions from the disk. -/
theorem common_lift (reg : LocalH2) :
    ∃ L : (Space × Space) →L[ℂ] Coeff,
      ∀ x y : Space, weakMap lap x = weakMap plain y → diskEval (L (x,y)) = restrictDisk x := by
  have local_lift (x y : Space) (he : weakMap lap x = weakMap plain y) :
      ∃ w : chosen, inclusion w = restrictDisk x := by
    obtain ⟨f, hf, hrep⟩ := reg x y he
    obtain ⟨w, hw⟩ := choose_extension (encode f hf)
    refine ⟨w, hw.trans (agrees_iff.mpr ?_)⟩
    filter_upwards [hrep] with p hp
    intro h
    rw [field, realise_encode]
    exact hp h
  obtain ⟨J, hJ⟩ := Helmholtz.InteriorGraph.disk_lift
    (weakMap lap) (weakMap plain) free_closed restrictDisk inclusion inclusion_injective local_lift
  exact ⟨chosen.subtypeL.comp J, fun x y he => (hJ x y he).1⟩

def localCost (L : (Space × Space) →L[ℂ] Coeff) (m B T : ℝ) :=
  ‖L‖ * freeCost m B T

theorem localCost_nonneg (L : (Space × Space) →L[ℂ] Coeff) (m B T : ℝ) :
    0 ≤ localCost L m B T :=
  mul_nonneg (norm_nonneg _) (freeCost_nonneg _ _ _)

/-- C. Lines 615–623. The same L is evaluated on the free graph at
each z. Retain the unweighted fields and their actual equation. -/
theorem entire_on_disk (L : (Space × Space) →L[ℂ] Coeff)
    (hL : ∀ x y : Space, weakMap lap x = weakMap plain y → diskEval (L (x,y)) = restrictDisk x)
    {n : Point → ℝ} {m B R T : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hn : Continuous n) (hl : ∀ x, m ≤ n x) (hb : ∀ x, n x ≤ B)
    (res : ∀ k : ℝ, SpatialGraph.cutoff (spatialLength B) ≤ k → ∀ f : Sample,
      k^2 * (∫ x, ‖f.val x‖^2) ≤ R^2 * ∫ x, ‖source n k f x‖^2)
    (hT : observationTime B R ≤ T) (H : Space)
    (harm : ∀ f : Sample, inner ℂ (lap f) H = 0) :
    ∃ V : ℂ → Coeff, Differentiable ℂ V ∧ V 0 = L (H,0) ∧
      (∀ z, ‖V z‖ ≤ localCost L m B T * (1+‖z‖)^3 * Real.exp (T*|z.im|) * ‖H‖) ∧
      ∃ u y : ℂ → Space, Differentiable ℂ u ∧ Differentiable ℂ y ∧
        u 0 = H ∧ y 0 = 0 ∧ (∀ z, weakMap lap (u z) = weakMap plain (y z)) ∧
        (∀ z, ∀ᵐ x : Point, y z x = z^2 * (n x : ℂ) * u z x) ∧
        (∀ z, V z = L (u z,y z)) ∧ (∀ z, diskEval (V z) = restrictDisk (u z)) := by
  obtain ⟨u,y,du,dy,hu,hy,hw,hmul,hg⟩ := free_entire hm hR hn hl hb res hT H harm
  refine ⟨fun z => L (u z,y z), L.differentiable.comp (du.prodMk dy), by simp only [hu, hy], ?_,
    u, y, du, dy, hu, hy, hw, hmul, fun _ => rfl, fun z => hL _ _ (hw z)⟩
  intro z
  have hnorm : ‖(u z,y z)‖ ≤ ‖u z‖ + ‖y z‖ := by
    change max ‖u z‖ ‖y z‖ ≤ _
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  refine (L.le_opNorm _).trans ?_
  exact (mul_le_mul_of_nonneg_left (hnorm.trans (hg z)) (norm_nonneg L)).trans_eq
    (by unfold localCost; ring)

#print axioms mem_ball
#print axioms local_mem
#print axioms ball_ae
#print axioms ball_norm
#print axioms mask_meas
#print axioms mask_le
#print axioms restrict_ae
#print axioms field_cont
#print axioms eval_bound
#print axioms eval_ae
#print axioms agrees_iff
#print axioms projection_identity
#print axioms inclusion_injective
#print axioms choose_extension
#print axioms common_lift
#print axioms localCost_nonneg
#print axioms entire_on_disk

end Helmholtz.WaveWindow.FirstWave.CommonDisk
end
