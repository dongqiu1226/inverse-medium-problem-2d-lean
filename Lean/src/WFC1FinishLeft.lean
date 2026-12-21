import WFC1FinishSeminorms
import WFC1FinishMass

/-! [Z], Chapters 4 and 8. The ordinary microlocal statements
refer to arbitrary sampled positive parameters and disk functions.
Finite frequencies and fibre infinity are separate hypotheses.
There are no detector fields, spectral labels or window indices. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol

def SmallScale (t : ℕ → ℝ) :=
  (∀ n, 0 < t n) ∧ (∀ n, t n ≤ 1) ∧ StrictAnti t ∧ Tendsto t atTop (𝓝 0)

def BoundedSymbols (g : ℕ → Full) :=
  ∀ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, GlobalBound d B (g n)

def VanishesNear (t : ℕ → ℝ) (g : ℕ → Full) (x : ℂ × ℂ) :=
  ∃ V ∈ 𝓝 x, ∀ d : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y ∈ V, ‖evaluate (g n) y‖ ≤ C*t n^d

structure LeftLocal (A : Op ℂ LocalOp) : Prop where
  /-- [Z], Chapters 4 and 8, the order-zero estimate at fibre infinity.
  Only the local L² mass of the output is used. S(1) symbol bounds in
  the probe convention do not impose a uniform right support condition.
  Off-diagonal terms small in L² need not have pointwise Schwartz tails. -/
  infinity : ∀ D, OrderSupport D → ∀ t, SmallScale t →
    ∀ (T : ℕ → P1Off.Op X) (g : ℕ → Full), BoundedSymbols g →
    (∀ n, LeftAt D (t n) (T n) (g n)) →
    ∀ u : ℕ → X, Moderate t u → Tail t u →
    ∀ z : ℂ, ‖z‖ < 4 → RigidStrip.Surface.TightAt t (fun n => T n (u n)) z
  /-- Compact momentum amplitudes have no high-frequency output. -/
  compact : ∀ D, OrderSupport D → ∀ t, SmallScale t →
    ∀ (T : ℕ → P1Off.Op X) (f : ℕ → Full), BoundedSymbols f →
    (∀ n, CompactAt D (f n)) → (∀ n, LeftKernel (t n) (f n) (T n)) →
    ∀ u : ℕ → X, Moderate t u → Tail t (fun n => T n (u n))
  /-- At finite frequencies, the classical inclusion for products
  with a left symbol. Vanishing on a neighbourhood plus uniform
  derivative bounds is equivalent to all-orders symbol vanishing. -/
  support : ∀ D, OrderSupport D → ∀ t, SmallScale t →
    ∀ (T : ℕ → P1Off.Op X) (g : ℕ → Full), BoundedSymbols g →
    (∀ n, LeftAt D (t n) (T n) (g n)) →
    ∀ u : ℕ → X, Moderate t u →
    ∀ x ∈ WF A t (fun n => T n (u n)), ‖x.1‖ < 4 → x ∈ WF A t u ∧ ¬ VanishesNear t g x

variable {M : Model ℂ} {J : ℕ} {f : Window J → Full}
    {T : Operators J Directions X} {A : Op ℂ LocalOp}

theorem Track.smallScale (t : Track J) : SmallScale t.h :=
  ⟨t.mesh.pos,t.mesh.upper,t.anti,t.mesh.zero⟩

theorem along_track (hf : FullSize 0 f) (t : Track J) :
    BoundedSymbols (fun i => f (t.pt i)) := by
  intro j
  obtain ⟨B,hB,L,H⟩ := bounded_large hf j
  exact ⟨B,hB,(t.large.eventually (eventually_ge_atTop L)).mono (fun i hi => H _ hi)⟩

theorem outside_vanish {x : ℂ × ℂ} {D : Set ℂ} {t : ℕ → ℝ} {g : ℕ → Full}
    (hd : IsClosed D) (hl : ∀ n, Lives D (g n)) (hx : x.1 ∉ D) :
    VanishesNear t g x := by
  refine ⟨Prod.fst ⁻¹' Dᶜ,(hd.isOpen_compl.preimage continuous_fst).mem_nhds hx,?_⟩
  intro d
  refine ⟨0,Eventually.of_forall ?_⟩
  intro n y hy
  have h : y.1 ∉ D := hy
  rw [evaluate,(hl n).2 _ (by rw [position_base];exact h),norm_zero,zero_mul]

theorem LeftLocal.readback (L : LeftLocal A) (bg : M.Background)
    (h : OrderZero M 0 T) (g : Window J → Full) (hr : ∀ w, Reads w (T w) (g w))
    (t : Track J) (v : ℕ → X) (hv : Moderate t.h v)
    (x : ℂ × ℂ) (hWF : x ∈ WF A t.h (fun i => T (t.pt i) (v i))) (hx : ‖x.1‖ < 4) :
    x.1 ∈ tsupport M.χ ∧ x ∈ WF A t.h v ∧
      ¬ ∃ V ∈ 𝓝 x, SmallOn t (fun w => evaluate (g w)) V := by
  obtain ⟨f,hf,hT⟩ := order_data h
  have he : f = g := funext fun w => reads_unique (w:=w) (hT w).reads (hr w)
  subst g
  obtain ⟨hw,hn⟩ := L.support _ (order_support bg) _ t.smallScale
    (fun i => T (t.pt i)) _ (along_track hf t) (fun i => hT _) v hv x hWF hx
  refine ⟨?_,hw,hn⟩
  by_contra hh
  exact hn (outside_vanish (isClosed_tsupport _) (fun i => (hT (t.pt i)).lives) hh)

theorem OrdinaryLeft.growth (L : OrdinaryLeft) (bg : M.Background)
    (h : OrderZero M 0 T) (t : Track J) {v : ℕ → X} (hv : Moderate t.h v) :
    Moderate t.h (fun i => T (t.pt i) (v i)) := by
  obtain ⟨f,hf,hT⟩ := order_data h
  obtain ⟨d,h⟩ := L.bound
  obtain ⟨B,hB,hl⟩ := along_track hf t d
  obtain ⟨C,hC,h⟩ := h B hB
  obtain ⟨j,E,hE,hv⟩ := hv
  refine ⟨j,C*E,by positivity,?_⟩
  filter_upwards [hl,hv] with i hi hvi
  rw [mul_assoc]
  exact (h _ (order_support bg) _ (t.mesh.pos i) (t.mesh.upper i) _ _ (hT _) hi _).trans
    (mul_le_mul_of_nonneg_left hvi hC)

#print axioms Track.smallScale
#print axioms along_track
#print axioms outside_vanish
#print axioms LeftLocal.readback
#print axioms OrdinaryLeft.growth
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
