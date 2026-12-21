import HourFOptical

/-! Open spherical charts for consecutive patches. The same compact
observation rectangle is used for the incident, intermediate, and
detector traces, including at the first and last indices. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

variable {r p i j a b : ℕ} {δ : ℝ} {rev : Bool} (h : LensData r p)

def port (i : ℕ) : Set ℂ :=
  {z | |z.re - i * spacing r| ≤ spacing r/32 ∧ |z.im| ≤ h.W/2}

def corridor (j : ℕ) : Set ℂ :=
  {z | z.re ∈ Ioo (j*spacing r - spacing r/4) (j*spacing r + 5*spacing r/4) ∧
       |z.im| < height h}

theorem port_closed (i : ℕ) : IsClosed (port h i) :=
  (isClosed_le (show Continuous (fun z : ℂ => |z.re-i*spacing r|) by fun_prop) continuous_const).inter
    (isClosed_le (show Continuous (fun z : ℂ => |z.im|) by fun_prop) continuous_const)

theorem port_tube (hi : i < 2^r) {z : ℂ} (hz : z ∈ port h i) : tube h z := by
  rw [tube,InStrip,east_eq,north_eq]
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (spacing_pos r).le
  have hn := abs_le.mp hz.1
  constructor
  · constructor <;> linarith [hn.1,hn.2,span hi,(spacing_bound r).2,spacing_pos r]
  · have hw : h.W/2 < height h := by
      unfold LensData.W height
      linarith [(width_bounds h.positive p).1]
    exact hz.2.trans_lt hw

theorem port_compact (hi : i < 2^r) : IsCompact (port h i) := by
  refine (isCompact_closedBall (0:ℂ) (1/2)).of_isClosed_subset (port_closed h i) ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact compact_axis h (tube_plateau h (port_tube h hi hz))

theorem patch_port (i : ℕ) : tsupport (disk_pieces h i).χ ⊆ port h i := by
  intro z hz
  have hh := piece_bounds r h.W chart (medium h) h.W_pos rfl disk_axis i hz
  have he := piece_support r h.W chart (medium h) h.W_pos rfl i hz
  have hs := h.patches (tsupport_comp_subset_preimage h.model.χ chart.symm.continuous he)
  rw [show inner ℝ (chart (axis 0)) z = z.re from east_eq z] at hh
  exact ⟨hh.trans (by linarith [spacing_pos r]),hs.2.2.le⟩

theorem port_pull (i : ℕ) (z : ℂ) :
    (move (spacing r))^[i] z ∈ port h i ↔ z ∈ port h 0 := by
  simp [port,move_re,move_im,abs_mul,abs_pow]

theorem port_shift {z : ℂ} (hz : z ∈ port h b) (j : ℕ) : shift r j b z ∈ port h j := by
  change |(shift r j b z).re-j*spacing r| ≤ spacing r/32 ∧ |(shift r j b z).im| ≤ h.W/2
  rw [shift_height,shift_re,jump,show z.re+(j*spacing r-b*spacing r)-j*spacing r =
    z.re-b*spacing r by ring]
  exact hz

theorem port_reverse {z : ℂ} (hz : z ∈ port h b) : (back (spacing r))^[b] z ∈ port h 0 :=
  port_shift h hz 0

theorem corridor_open (j : ℕ) : IsOpen (corridor h j) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem corridor_plateau (hj : j+1 < 2^r) {z : ℂ} (hz : z ∈ corridor h j) :
    plateau h z := by
  rw [plateau,InStrip,east_eq,north_eq]
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (spacing_pos r).le
  have hh := span hj
  rw [Nat.cast_add,Nat.cast_one] at hh
  refine ⟨?_,hz.2⟩
  constructor <;> linarith [hz.1.1,hz.1.2,(spacing_bound r).2,spacing_pos r]

theorem corridor_round (hj : j+1 < 2^r) :
    IsRound (medium h) (frequency r) (corridor h j)
      (fun z => mercator (frequency r) z.re z.im) := by
  apply round_strip h (corridor_open h j) (fun _ hz => corridor_plateau h hj hz)
  intro x hx y hy
  apply abs_lt.mpr
  constructor <;> linarith [hx.1.1,hx.1.2,hy.1.1,hy.1.2,spacing_pos r]

theorem corridor_port (hj : j+1 < 2^r) (hi : i = j ∨ i = j+1) :
    port h i ⊆ corridor h j := by
  intro z hz
  have hi' : i < 2^r := by omega
  have h₀ := (port_tube h hi' hz).2
  rw [north_eq] at h₀
  refine ⟨?_,h₀⟩
  have h₁ := abs_le.mp hz.1
  rcases hi with rfl|rfl
  · constructor <;> linarith [h₁.1,h₁.2,spacing_pos r]
  · rw [Nat.cast_add,Nat.cast_one] at h₁
    constructor <;> linarith [h₁.1,h₁.2,spacing_pos r]

theorem corridor_free (hi : i ≠ j) (hi' : i ≠ j+1) {z : ℂ} (hz : z ∈ corridor h j) :
    z ∉ tsupport (disk_pieces h i).χ := by
  intro hn
  have h₀ := abs_le.mp (patch_port h i hn).1
  rcases lt_or_gt_of_ne hi with hs|hs
  · have ht : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hs
    linarith [h₀.2,mul_le_mul_of_nonneg_right ht (spacing_pos r).le,hz.1.1,spacing_pos r]
  have ht : (j:ℝ)+2 ≤ i := by exact_mod_cast (show j+2 ≤ i by omega)
  linarith [h₀.1,mul_le_mul_of_nonneg_right ht (spacing_pos r).le,hz.1.2,spacing_pos r]

def Hop (rev : Bool) (a b : ℕ) : Prop := if rev then a = b+1 else b = a+1

theorem Hop.distance (hab : Hop rev a b) (r : ℕ) :
    (b:ℝ)*spacing r - a*spacing r = orient rev * (π/frequency r) := by
  rw [half_length]
  cases rev <;> simp [Hop,orient] at hab ⊢ <;> rw [hab,Nat.cast_add,Nat.cast_one] <;> ring

theorem Hop.labels (hab : Hop rev a b) :
    a = min a b ∨ a = min a b+1 := by
  cases rev <;> simp [Hop] at hab <;> omega

theorem Hop.opposite (hab : Hop rev a b) : Hop (!rev) b a := by
  cases rev <;> exact hab

theorem Hop.valid (hab : Hop rev a b) (ha : a < 2^r) (hb : b < 2^r) :
    min a b+1 < 2^r := by
  cases rev <;> simp [Hop] at hab <;> omega

theorem Hop.image (hab : Hop rev a b) (r : ℕ) (z : ℂ) :
    shift r b a z = conj z + ((orient rev * (π/frequency r) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [shift_re,jump,hab.distance r]
  rw [shift_im,Complex.add_im,Complex.conj_im,Complex.ofReal_im,add_zero]
  have hh : (-1:ℝ)^b * (-1)^a = -1 := by
    have hn (n : ℕ) : (-1:ℝ)^n * (-1)^n = 1 := by rw [← mul_pow];simp
    cases rev <;> simp [Hop] at hab
    · rw [hab,pow_succ,mul_right_comm,hn,one_mul]
    · rw [hab,pow_succ,← mul_assoc,hn,one_mul]
  rw [hh,neg_one_mul]

theorem Hop.antipode (hab : Hop rev a b) (r : ℕ) (z : ℂ) :
    mercator (frequency r) (shift r b a z).re (shift r b a z).im =
      -mercator (frequency r) z.re z.im := by
  rw [hab.image r]
  simpa only [Complex.add_re,Complex.conj_re,Complex.ofReal_re,Complex.add_im,
    Complex.conj_im,Complex.ofReal_im,add_zero] using mercator_flip (frequency_pos r) z.re z.im rev

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
