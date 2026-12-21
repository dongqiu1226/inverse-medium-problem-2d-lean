import HourCStaticFamily
import Helmholtz.P1S4Zoom
import WFA1Scale

/-!
The spatial dilation has an extra small factor on every positive
derivative of the metric. This is essential in a commutator divided by
the original h. Record the operands of ordinary static products along
with sets outside which all symbol coefficients vanish.
-/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}

def rho : ℝ := 39/40
def unit (h : ℝ) := h ^ rho

structure UniformMetric (m : ℝ → Plane → ℝ) : Prop where
  bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ContDiff ℝ ∞ (m h) ∧ ∀ x, c ≤ m h x ∧ m h x ≤ C
  derivatives : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x,
    ‖iteratedFDeriv ℝ j (P1S4Local.zoom (m h) 0 (unit h)) x‖ ≤ C * unit h

theorem dilate_metric (hm : Smoothing m) : UniformMetric m := by
  refine ⟨hm.1,?_⟩
  intro j hj
  obtain ⟨C,hC,h⟩ := hm.2.2 j hj
  obtain ⟨_,_,_,_,hsm⟩ := hm.1
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,h,hsm] with h hh hu hs x
  have hp : 0 < h := hh
  have hL : 0 < unit h := by unfold unit; positivity
  refine (P1S4Local.zoom_order hs.1 0 hL j x).trans
    ((mul_le_mul_of_nonneg_right (hu _) (pow_nonneg hL.le j)).trans_eq ?_)
  rw [mul_assoc,unit,←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
  unfold rho
  congr 2
  ring

theorem unit_gain (hh : 0 < h) : unit h * P1S4Moving.gap h = h := by
  rw [unit,P1S4Moving.gap,←Real.rpow_add hh,rho]
  norm_num

theorem convert_rapid (hh : 0 < h) (hu : h ≤ 1) (N : ℕ) :
    P1S4Moving.gap h ^ (40*N) ≤ h^(N:ℝ) := by
  rw [P1S4Moving.gap,←Real.rpow_mul_natCast hh.le]
  apply Real.rpow_le_rpow_of_exponent_ge hh hu
  push_cast
  linarith

theorem gain_forty (hh : 0 < h) :
    P1S4Moving.gap h ^ 40 = h := by
  rw [P1S4Moving.gap,←Real.rpow_mul_natCast hh.le]
  norm_num

def filterOp (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (h : ℝ) : Op :=
  propagator (P1S4Resolvent.resolvent (m h) h) χ h 0

def clockOp (m : ℝ → Plane → ℝ) (p : Program χ) (h : ℝ) : Op :=
  p.Q (P1S4Resolvent.resolvent (m h) h)

inductive Letter
  | compact (f : Pair → ℝ) (hs : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
  | cutoff (b : Kernel) (A : ℝ → Op) (hb : Cutoff b A)
  | energy (χ : ℝ → ℝ) (hc : Profile χ)
  | clock (χ : ℝ → ℝ) (p : Program χ)
  | family (A : Family)
  | derivative (A : Family)
  | adj (f : Letter)
  | diff (A : Family)
  | fixedDiff (f : Pair → ℝ) (hs : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)

def Acts (m : ℝ → Plane → ℝ) (h : ℝ) : Letter → Op → Set Pair → Prop
  | .compact f _ _, X, S => X = action h f ∧ S = Function.support f
  | .cutoff b A _, X, S => X = A h ∧ S = tsupport (b h)
  | .energy χ _, X, S => X = filterOp m χ h ∧ S = {z | level (m h) z ∈ tsupport χ}
  | .clock _ p, X, S => X = clockOp m p h ∧ S = univ
  | .family A, X, S => ∃ θ s, A.Region θ s ∧ X = A.quant h θ s ∧ S = Function.support (A.test θ s)
  | .derivative A, X, S => ∃ θ s, A.Region θ s ∧ X = A.rate h θ s ∧ S = univ
  | .adj f, X, S => ∃ Y : Op, Acts m h f Y S ∧ X = Y†
  | .diff A, X, S => ∃ θ s, A.Region θ s ∧ X = 1 - A.quant h θ s ∧ S = {z | A.test θ s z ≠ 1}
  | .fixedDiff f _ _, X, S => X = 1 - action h f ∧ S = {z | f z ≠ 1}

inductive Product (m : ℝ → Plane → ℝ) (h : ℝ) : List Letter → Op → Set Pair → Prop
  | single {f X S} (hf : Acts m h f X S) : Product m h [f] X S
  | split {p q X Y S T} (hx : Product m h p X S) (hy : Product m h q Y T) :
      Product m h (p ++ q) (X*Y) (S ∩ T)

/-- [Z] Chapters 4 and 14. All-orders product locality for a fixed
finite word of ordinary dilated symbols and spectral multipliers.
A vanishing pointwise product gives zero at every order by locality
of the coefficient jets. No translated propagation is included. -/
def Locality : Prop :=
  ∀ m : ℝ → Plane → ℝ, UniformMetric m → ∀ L : List Letter, ∀ n : ℕ,
    ∀ᶠ C : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ (X : Op) (S : Set Pair), Product m h L X S → (∀ z, z ∉ S) →
      ‖X‖ ≤ C * P1S4Moving.gap h ^ n

theorem large_h (hl : Limit m σ a) :
    ∀ᶠ l in atTop, 0 < σ l ∧ σ l ≤ 1 := by
  filter_upwards [hl.1.eventually self_mem_nhdsWithin,hl.1.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with l hh hu
  exact ⟨hh,(show σ l < 1 from hu).le⟩

abbrev Along (σ : ℕ → ℝ) (P : ℝ → ℝ → Prop) :=
  ∀ᶠ E : ℝ in atTop, ∀ᶠ l in atTop, P E (σ l)

theorem Along.all {ι : Type} [Finite ι] {P : ι → ℝ → ℝ → Prop}
    (h : ∀ i, Along σ (P i)) : Along σ (fun E h => ∀ i, P i E h) := by
  filter_upwards [eventually_all.mpr h] with E hE
  exact eventually_all.mpr hE

theorem Locality.rapid (law : Locality) (hm : Smoothing m) (hl : Limit m σ a)
    (L : List Letter) (N : ℕ) : Along σ (fun E h =>
      ∀ (X : Op) (S : Set Pair), Product m h L X S → (∀ z, z ∉ S) → ‖X‖ ≤ E*h^(N:ℝ)) := by
  filter_upwards [law m (dilate_metric hm) L (40*N),eventually_ge_atTop (0:ℝ)] with E hE hC
  filter_upwards [hl.1.eventually hE,large_h hl] with l h hσ X S hX hs
  exact (h X S hX hs).trans (mul_le_mul_of_nonneg_left
    (convert_rapid hσ.1 hσ.2 N) hC)

theorem Locality.tiny (law : Locality) (hm : Smoothing m) (hl : Limit m σ a)
    (L : List Letter) (N : ℕ) : Along σ (fun E h =>
      ∀ (X : Op) (S : Set Pair), Product m h L X S → (∀ z, z ∉ S) →
        ‖X‖ ≤ E*small h N) :=
  (law m (dilate_metric hm) L (order N)).mono fun _ hh => hl.1.eventually hh

#print axioms dilate_metric
#print axioms Locality.rapid
end Helmholtz.StaticConstruction
end
