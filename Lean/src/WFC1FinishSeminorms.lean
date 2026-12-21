import WFC1FinishProbes

/-! [Z], Chapter 4. Ordinary left symbol estimates. These are fixed
parameter estimates with a finite input seminorm for each desired
output seminorm. The constants are chosen before the amplitude, input
parameter, and operators. No frequency windows occur in the rules. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol

structure FiniteControl where
  order : ℕ → ℕ
  cost : ℕ → ℝ → ℝ

def Controlled (c : FiniteControl) (f g : Full) :=
  ∀ j : ℕ, ∀ B : ℝ, 0 ≤ B → GlobalBound (c.order j) B f →
    GlobalBound j |c.cost j B| g

def JointControl (c : FiniteControl) (f g a : Full) :=
  ∀ j : ℕ, ∀ B : ℝ, 0 ≤ B → GlobalBound (c.order j) B f → GlobalBound (c.order j) B g →
    GlobalBound j |c.cost j B| a

def RemainderControl (c : FiniteControl) (s : ℝ) (f g : Full) :=
  ∀ j : ℕ, ∀ B : ℝ, 0 ≤ B → GlobalBound (c.order j) B f →
    ∀ y, ‖evaluate g y - evaluate f y‖ ≤ |c.cost j B| * s^j

def OrderSupport (D : Set ℂ) :=
  IsClosed D ∧ D ⊆ Metric.closedBall (0:ℂ) (1/2)

def CompactAt (D : Set ℂ) (f : Full) :=
  Lives D f ∧ ∀ x : Space, x ∉ box → f x = 0

/-- The two cutoff regions are separated. On the output support
the fixed right multiplier equals one on a whole neighbourhood. -/
theorem mask_one {D : Set ℂ} (hd : OrderSupport D) (z : ℂ) (hz : z ∈ D) :
    ∀ᶠ x in 𝓝 z, spatialMask x = 1 := by
  have hz' : z ∈ Metric.ball (0:ℂ) (3/4) :=
    Metric.closedBall_subset_ball (by norm_num) (hd.2 hz)
  filter_upwards [Metric.isOpen_ball.mem_nhds hz'] with x hx
  exact RigidStrip.posCap.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)

structure OrdinaryLeft : Prop where
  /-- Right multiplication by a smooth spatial cutoff which is one
  near the base support of a compact symbol. -/
  mask : ∀ D, OrderSupport D → (∀ z ∈ D, ∀ᶠ x in 𝓝 z, spatialMask x = 1) →
    ∃ c d : FiniteControl, ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∀ (f : Full) (T : P1Off.Op X), CompactAt D f → LeftKernel s f T →
    ∃ g, LeftAt D s T g ∧ Controlled c f g ∧ RemainderControl d s f g
  /-- Symbol continuity of the ordinary order-zero product. -/
  product : ∀ D, OrderSupport D →
    ∃ c : FiniteControl, ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∀ (T U : P1Off.Op X) (f g : Full), LeftAt D s T f → LeftAt D s U g →
    ∃ a, LeftAt D s (T.comp U) a ∧ JointControl c f g a
  /-- The weak commutator with a differential operator, divided by
  the parameter. The input has compact momentum support. -/
  commutator : ∀ D, OrderSupport D → ∀ M : Model ℂ,
    ∃ c : FiniteControl, ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∀ (f : Full) (T : P1Off.Op X), CompactAt D f → LeftKernel s f T →
    ∃ U g, LeftAt D s U g ∧ Controlled c f g ∧
      ∀ x y, Graph M s x y → Graph M s (T x) (T y + s • U x)
  /-- Calderón–Vaillancourt on an order-zero left symbol. -/
  bound : ∃ d : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ D, OrderSupport D → ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ (T : P1Off.Op X) (f : Full), LeftAt D s T f → GlobalBound d B f →
      ∀ x, ‖T x‖ ≤ C*‖x‖

variable {J : ℕ} {M : Model ℂ} {c : FiniteControl} {f g a : Window J → Full}

theorem order_support (bg : M.Background) : OrderSupport (tsupport M.χ) := by
  refine ⟨isClosed_tsupport _,?_⟩
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (bg.inside _ hz).1

theorem bounded_large (hf : FullSize 0 f) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ Large (fun w => GlobalBound d B (f w)) := by
  obtain ⟨B,hB,h⟩ := hf d
  refine ⟨B,hB,h.mono ?_⟩
  intro w hw
  simpa only [GlobalBound,RealWindow.weight,pow_zero,div_one,mul_one] using hw

theorem GlobalBound.raise {a : Full} {j : ℕ} {C D : ℝ} (h : GlobalBound j C a)
    (hh : C ≤ D) : GlobalBound j D a :=
  fun α ha d hd x y => (h α ha d hd x y).trans hh

theorem controlled_size (hf : FullSize 0 f) (h : ∀ w, Controlled c (f w) (g w)) : FullSize 0 g := by
  intro j
  obtain ⟨B,hB,hf⟩ := bounded_large hf (c.order j)
  refine ⟨|c.cost j B|,abs_nonneg _,hf.mono ?_⟩
  intro w hw
  simpa only [GlobalBound,RealWindow.weight,pow_zero,div_one,mul_one] using h w j B hB hw

theorem joint_size (hf : FullSize 0 f) (hg : FullSize 0 g)
    (h : ∀ w, JointControl c (f w) (g w) (a w)) : FullSize 0 a := by
  intro j
  obtain ⟨B,hB,hf⟩ := bounded_large hf (c.order j)
  obtain ⟨C,hC,hg⟩ := bounded_large hg (c.order j)
  refine ⟨|c.cost j (max B C)|,abs_nonneg _,(hf.and hg).mono ?_⟩
  intro w hw
  have hh := h w j (max B C) (hB.trans (le_max_left _ _))
    (hw.1.raise (le_max_left _ _)) (hw.2.raise (le_max_right _ _))
  simpa only [GlobalBound,RealWindow.weight,pow_zero,div_one,mul_one] using hh

theorem controlled_error (hf : FullSize 0 f)
    (h : ∀ w, RemainderControl c w.k⁻¹ (f w) (g w)) (t : Track J) :
    SmallOn t (fun w y => evaluate (g w) y - evaluate (f w) y) univ := by
  intro j
  obtain ⟨B,hB,L,hl⟩ := bounded_large hf (c.order j)
  refine ⟨|c.cost j B|,?_⟩
  filter_upwards [t.large.eventually (eventually_ge_atTop L)] with i hi
  exact fun y _ => h (t.pt i) j B hB (hl _ hi) y

end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
