import HourCSequence
import Helmholtz.P1S6AxisCartesian

/-!
The complement of two concrete horizontal cutoffs is characteristic
on the support of the lens copies. A patch-to-patch excursion with
large final horizontal momentum is excluded by the genuine Hamilton
flow of this lens.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.Strip
open RigidStrip (Optics Mesh scale medium Margin east north select east_eq)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {J r p : ℕ} {h : LensData r p} {δ : ℝ}
    {F : ℝ → DiskOp} {B : ℂ → ℂ} {A : Op ℂ LocalOp} {lee : LeeFlow (Phase ℂ)}
    {l m : ℕ} {v u : Window J → X}

theorem data_of_optics (o : Optics F A lee B) (h : LensData r p) :
    BackgroundData (medium h) F B :=
  ⟨(disk_margin h).1,(disk_margin h).2.1,disk_frequency h,o.normal,o.fundamental,
    fun k hk => (o.free k hk).1,fun k hk => (o.free k hk).2⟩

/-- Zworski, Ch. 8, pseudolocality of the order-zero symbol 1−b
on an interior chart. This is a statement for any fixed symbol and
any moderate sequence. It has no scattering or frequency windows. -/
def UnitCutoff (A : Op ℂ LocalOp) : Prop :=
  ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → StrictAnti t → Tendsto t atTop (𝓝 0) →
  ∀ v : ℕ → X, Moderate t v → ∀ b : Slice ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
  ∀ x : ℂ × ℂ, ‖x.1‖ < 4 → (∀ᶠ y in 𝓝 x, b y = 1) →
  x ∉ WF A t (fun i => v i - realOp A (t i) b (v i))

def Admissible (h : LensData r p) (δ : ℝ) (A : Op ℂ LocalOp)
    (l : ℕ) (v : Window J → X) :=
  Estimate l 0 v ∧
    ∀ t : Track J, ∀ x ∈ WF A t.h (fun i => v (t.pt i)), x.1 ∈ tsupport (medium h).χ →
      (medium h).Char x ∧ |x.2.re| ≤ 1-δ

theorem Admissible.weaken (hv : Admissible h δ A l v) (hm : l ≤ m) :
    Admissible h δ A m v := ⟨hv.1.weaken hm,hv.2⟩

theorem Admissible.separation (hv : Admissible h δ A l v) (d : Margin h δ)
    (t : Track J) (x : ℂ × ℂ) (hx : x ∈ WF A t.h (fun i => v (t.pt i)))
    (hd : x.1 ∈ tsupport (medium h).χ) :
    Real.sqrt δ ≤ |x.2.im| ∧ |x.2.im| ≤ 1 := by
  obtain ⟨hc,he⟩ := hv.2 t x hx hd
  refine ⟨(medium h).off_cone d.pos d.small hc (d.patch _ hd).1 he,?_⟩
  have hn := ((disk_margin h).1.range x.1).2
  unfold Model.Char at hc
  exact (Complex.abs_im_le_norm _).trans (by nlinarith)

theorem admissible_zero (h : LensData r p) (δ : ℝ) (hL : Localization A) (l : ℕ) :
    Admissible h δ A l (fun _ : Window J => 0) := by
  refine ⟨⟨0,le_rfl,0,by simp⟩,?_⟩
  intro t x hx hd
  exact (zero_wf t.mesh.pos t.anti t.mesh.zero hL
    (by linarith [((disk_margin h).1.inside _ hd).1] : ‖x.1‖ < 4) hx).elim

theorem silent_add {t : ℕ → ℝ} {u v : ℕ → X} {x : ℂ × ℂ}
    (hu : silent t u x) (hv : silent t v x) : silent t (fun i => u i + v i) x := by
  obtain ⟨r,hr,h⟩ := hu
  obtain ⟨s,hs,g⟩ := hv
  refine ⟨min r s,lt_min hr hs,fun φ hφ hc ht d => ?_⟩
  obtain ⟨C,hC⟩ := h φ hφ hc (ht.trans (Metric.ball_subset_ball (min_le_left _ _))) d
  obtain ⟨D,hD⟩ := g φ hφ hc (ht.trans (Metric.ball_subset_ball (min_le_right _ _))) d
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with i hi hj
  intro ξ hξ
  rw [sample,inner_add_right,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (hi ξ (Metric.ball_subset_ball (min_le_left _ _) hξ))
    (hj ξ (Metric.ball_subset_ball (min_le_right _ _) hξ)))

theorem wf_add_window (t : Track J) (loc : Localization A) (hu : Estimate l 0 u)
    (hv : Estimate l 0 v) {x : ℂ × ℂ} (hd : ‖x.1‖ < 4)
    (hx : x ∈ WF A t.h (fun i => u (t.pt i) + v (t.pt i))) :
    x ∈ WF A t.h (fun i => u (t.pt i)) ∨ x ∈ WF A t.h (fun i => v (t.pt i)) := by
  by_contra! hn
  have test := loc t.h t.mesh.pos t.anti t.mesh.zero
  exact (test _ (t.moderate (hu.add hv)) x hd).mpr (silent_add
    ((test _ (t.moderate hu) x hd).mp hn.1) ((test _ (t.moderate hv) x hd).mp hn.2)) hx

theorem Admissible.add (hu : Admissible h δ A l u) (hv : Admissible h δ A l v)
    (loc : Localization A) : Admissible h δ A l (fun w => u w + v w) := by
  refine ⟨hu.1.add hv.1,?_⟩
  intro t x hx hd
  have hx' : ‖x.1‖ < 4 := by linarith [((disk_margin h).1.inside _ hd).1]
  rcases wf_add_window t loc hu.1 hv.1 hx' hx with h₁|h₂
  · exact hu.2 t x h₁ hd
  exact hv.2 t x h₂ hd

set_option maxHeartbeats 1200000 in
theorem admissible_initial (o : Optics F A lee B) (cut : UnitCutoff A) (d : Margin h δ) :
    Admissible h δ A J (diskChannel (medium h) F A (select δ) (physicalP (J := J) (medium h))).u := by
  have data := data_of_optics o h
  have hs := RigidStrip.select_smooth d.pos
  have hc := RigidStrip.select_compact δ
  refine ⟨initial_size data o.zero hs hc,?_⟩
  intro t x hx hd
  let a := select δ false + select δ true
  have h₁ : ContDiff ℝ ∞ a := (hs false).add (hs true)
  have h₂ : HasCompactSupport a := (hc false).add (hc true)
  let y := fun w : Window J => total (medium h) (F w.k) w.k⁻¹ w.aux.2
  let z := fun w : Window J => realOp A w.k⁻¹ a (y w)
  have hz : Estimate J 0 z := projected_size data o.zero h₁ h₂
  have hy : Estimate J 0 y := total_size data
  have he : x ∈ WF A t.h (fun i => y (t.pt i) - z (t.pt i)) := by
    simpa only [diskChannel,offAxis,projected,y,z,a,map_add,ContinuousLinearMap.add_apply] using hx
  have hD := (data.bg.inside _ hd).1
  have hx' : ‖x.1‖ < 4 := by linarith
  have hw : x ∈ WF A t.h (fun i => y (t.pt i)) := by
    rcases wf_sub t.mesh.pos t.mesh.upper t.anti t.mesh.zero o.loc
      (t.moderate hy) (t.moderate hz) hx' he with h|h
    · exact h
    exact (o.pseudo t.h t.mesh.pos t.anti t.mesh.zero _ (t.moderate hy) a h₁ h₂ x h hx').1
  have hchar := plane_wf (medium h) lee data.bg data.support t.mesh.pos t.mesh.upper
    t.mesh.zero t.anti o.principle o.loc o.normal o.fundamental
    (F := fun i => F (t.pt i).k) (fun i => (o.free _ (window_k (t.pt i))).1)
    (fun i => (o.free _ (window_k (t.pt i))).2) (fun i => (t.pt i).aux.2) x hw hd
  refine ⟨hchar,?_⟩
  by_contra! hn
  have hbound : ‖x.2‖ ≤ 1 := by
    unfold Model.Char at hchar
    nlinarith [(data.bg.range x.1).2]
  exact cut t.h t.mesh.pos t.anti t.mesh.zero _ (t.moderate hy) a h₁ h₂ x hx'
    (RigidStrip.select_sum d.pos d.small hD hbound hn.le) he

#print axioms Admissible.separation
#print axioms Admissible.add
#print axioms admissible_initial
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
