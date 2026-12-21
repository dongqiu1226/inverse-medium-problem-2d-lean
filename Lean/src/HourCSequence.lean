import HourCPhysicalPatch
import HourFProjection

/-!
Uniform size estimates for the off-axis input and conversions between
the continuous window and the sequences used by the wavefront tests.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open RigidStrip (Optics Mesh scale medium Margin)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {J : ℕ} {M : Model ℂ} {F : ℝ → DiskOp} {B : ℂ → ℂ}
  {A : Op ℂ LocalOp} {q : Bool → Slice ℂ} {l m : ℕ} {v : Window J → X}

structure Track (J : ℕ) where
  pt : ℕ → Window J
  large : Tendsto (fun i => (pt i).N) atTop atTop
  anti : StrictAnti (fun i => (pt i).k⁻¹)

abbrev Track.h (t : Track J) := fun i => (t.pt i).k⁻¹

theorem h_zero (w : ℕ → Window J) (h : Tendsto (fun i => (w i).N) atTop atTop) :
    Tendsto (fun i => (w i).k⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun i => (w i).mid) h)

theorem Track.mesh (t : Track J) :
    Mesh (fun i => (t.pt i).N) (fun i => (t.pt i).k) :=
  RigidStrip.mesh_of_window (fun i => ⟨(t.pt i).large,(t.pt i).lo⟩)
    t.large t.anti (h_zero _ t.large)

theorem Track.moderate (t : Track J) (hv : Estimate l 0 v) :
    Moderate t.h (fun i => v (t.pt i)) := by
  obtain ⟨C,hC,T,hT⟩ := hv
  refine ⟨l,C,hC,?_⟩
  filter_upwards [t.large.eventually (eventually_ge_atTop T)] with i hi
  have hw := hT (t.pt i) hi
  simp only [RealWindow.weight,pow_zero,div_one] at hw
  rw [Track.h,inv_pow,inv_inv]
  exact hw.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (t.pt i).pos.le (t.pt i).mid l) hC)

theorem cutoff_bound (J : ℕ) (hz : ZeroEstimate A) {a : Slice ℂ}
    (hs : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ Large fun w : Window J => ‖realOp A w.k⁻¹ a‖ ≤ C := by
  by_contra! hn
  have bad (i : ℕ) : ∃ w : Window J, (i:ℝ) ≤ w.N ∧ (i:ℝ) < ‖realOp A w.k⁻¹ a‖ := by
    have h := hn i (Nat.cast_nonneg i)
    unfold Large at h
    push_neg at h
    exact h i
  choose w hlarge hbig using bad
  have ht := h_zero w (tendsto_atTop_mono hlarge tendsto_natCast_atTop_atTop)
  obtain ⟨C,hC⟩ := hz _ (fun i => inv_pos.mpr (w i).kpos) ht (fun _ => a) (fixed hs hc)
  obtain ⟨i,hi,hc⟩ := (hC.and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C))).exists
  exact (hbig i).not_ge (hi.trans hc)

theorem total_size (data : BackgroundData M F B) :
    Estimate J 0 (fun w : Window J => total M (F w.k) w.k⁻¹ w.aux.2) := by
  let d := Real.sqrt (area.real univ)
  let V := baseOp area coordinates M
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  refine ⟨d+93*‖V‖*d,by positivity,1,?_⟩
  intro w _
  let u := beam (w.k⁻¹)⁻¹ w.aux.2
  have he : ‖u‖ = d := by
    rw [show d = _ from congrArg Real.sqrt (beam_energy (w.k⁻¹)⁻¹ w.aux.2).symm,
      Real.sqrt_sq (norm_nonneg _)]
  have hv := V.le_opNorm u
  rw [he] at hv
  have hp := w.kpos
  have hk := window_k w
  have hr := (background_eq M data.bg data.support (inv_pos.mpr hp)
    (inv_le_one_of_one_le₀ hk) (data.gps w.k hk)).2
  rw [inv_inv] at hr
  have hx := ((R M (F w.k)).le_opNorm (V u)).trans
    (mul_le_mul hr hv (norm_nonneg _) (by positivity))
  refine (norm_add_le u (R M (F w.k) (V u))).trans ?_
  rw [he,RealWindow.weight,pow_zero,div_one]
  calc
    _ ≤ d*w.k + (93*w.k)*(‖V‖*d) := add_le_add (le_mul_of_one_le_right hd hk) hx
    _ = (d+93*‖V‖*d)*w.k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left w.hi (by positivity)

theorem projected_size (data : BackgroundData M F B) (hz : ZeroEstimate A) {a : Slice ℂ}
    (hs : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    Estimate J 0 (fun w : Window J => projected M A a (F w.k) w.k⁻¹ w.aux.2) := by
  obtain ⟨C,hC,h⟩ := cutoff_bound J hz hs hc
  obtain ⟨D,hD,hd⟩ := total_size (J := J) data
  refine ⟨C*D,by positivity,(h.and hd).mono ?_⟩
  intro w hw
  rw [mul_assoc]
  exact ((realOp A w.k⁻¹ a).le_opNorm _).trans
    (mul_le_mul hw.1 hw.2 (norm_nonneg _) hC)

theorem initial_size (data : BackgroundData M F B) (hz : ZeroEstimate A)
    (hs : ∀ rev, ContDiff ℝ ∞ (q rev)) (hc : ∀ rev, HasCompactSupport (q rev)) :
    Estimate J 0 (diskChannel M F A q (physicalP (J := J) M)).u := by
  have hh := ((projected_size (J := J) data hz (hs false) (hc false)).add
    (projected_size data hz (hs true) (hc true))).neg
  simpa only [diskChannel,offAxis,sub_eq_add_neg] using (total_size data).add hh

theorem response_size (data : BackgroundData M F B) (hv : Estimate l 0 v) :
    Estimate (l+J) 0 (fun w => R M (F w.k) (v w)) := by
  obtain ⟨C,hC,h⟩ := hv
  refine ⟨93*C,by positivity,h.mono ?_⟩
  intro w hw
  have hk := window_k w
  have hr := (background_eq M data.bg data.support (inv_pos.mpr w.kpos)
    (inv_le_one_of_one_le₀ hk) (data.gps _ hk)).2
  rw [inv_inv] at hr
  have he := hr.trans (mul_le_mul_of_nonneg_left w.hi (by norm_num))
  have := w.pos
  refine ((R M (F w.k)).le_opNorm _).trans
    ((mul_le_mul he hw (norm_nonneg _) (by positivity)).trans_eq ?_)
  simp only [RealWindow.weight,pow_zero,div_one,pow_add]
  ring

#print axioms Track.moderate
#print axioms cutoff_bound
#print axioms initial_size
#print axioms response_size
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
