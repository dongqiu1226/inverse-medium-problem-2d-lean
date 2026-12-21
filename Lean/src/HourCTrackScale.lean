import HourCHomogeneous

/-!
Uniformity along every sequence, including directions chosen as a
function of the two frequencies. A polynomial factor N^l costs at
most l powers of the inverse semiclassical parameter on these tracks.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol
open Helmholtz.Instability.Strip
open RigidStrip (medium Margin Optics select)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {J r p l m : ℕ} {h : LensData r p} {δ c : ℝ}
    {F : ℝ → DiskOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)} {A : Op ℂ LocalOp}
    {M : Model ℂ} {bg : M.Background} {hc : 0 < c}
    {T U : Operators J Directions X} {v u : Window J → X}

variable {t : Track J} {z : ℕ → X} {f : Window J → ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)}

theorem restore_bound (l d : ℕ) (w : Window J) {a C : ℝ} (ha : 0 ≤ a)
    (h : a ≤ C*w.k⁻¹^(d+l)) : w.N^l*a ≤ C*w.k⁻¹^d := by
  refine (mul_le_mul (pow_le_pow_left₀ w.pos.le w.mid l) h ha
    (pow_nonneg w.kpos.le l)).trans_eq ?_
  have hk := w.kpos
  rw [pow_add,inv_pow,inv_pow]
  field_simp

theorem negligible_scale (hz : Negligible t.h z) (l : ℕ) :
    Negligible t.h (fun i => (t.pt i).N^l • z i) := by
  intro d
  obtain ⟨C,hC⟩ := hz (d+l)
  refine ⟨C,hC.mono ?_⟩
  intro i hi
  rw [norm_smul,Real.norm_of_nonneg (pow_pos (t.pt i).pos _).le]
  exact restore_bound l d _ (norm_nonneg _) hi

theorem wf_scale (A : Op ℂ LocalOp) (t : Track J) (z : ℕ → X) (l : ℕ) :
    WF A t.h (fun i => (t.pt i).N^l • z i) ⊆ WF A t.h z := by
  intro x hx
  rintro ⟨a,ha,hc,he,hn⟩
  apply hx
  refine ⟨a,ha,hc,he,?_⟩
  have heq (i : ℕ) : realOp A (t.h i) a ((t.pt i).N^l • z i) =
      (t.pt i).N^l • realOp A (t.h i) a (z i) :=
    ((realOp A (t.h i) a).restrictScalars ℝ).map_smul _ _
  simp only [heq]
  exact negligible_scale (t := t) (z := fun i => realOp A (t.h i) a (z i)) hn l

theorem rescale_vector (l : ℕ) (h : Estimate m 0 v) :
    Estimate (l+m) 0 (fun w => w.N^l • v w) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,h.mono ?_⟩
  intro w hw
  rw [norm_smul,Real.norm_of_nonneg (pow_pos w.pos _).le]
  refine (mul_le_mul_of_nonneg_left hw (pow_pos w.pos _).le).trans_eq ?_
  rw [RealWindow.weight,RealWindow.weight,pow_zero,div_one,div_one,pow_add,mul_left_comm]

theorem SmallOn.normalize (h : SmallOn t f V) (l : ℕ) :
    SmallOn t (fun w y => (w.N^l)⁻¹ • f w y) V := by
  intro d
  obtain ⟨C,hC⟩ := h d
  refine ⟨C,hC.mono ?_⟩
  intro i hi y hy
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pow_pos (t.pt i).pos _)).le]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (t.pt i).large))).trans (hi y hy)

theorem SmallOn.restore (h : SmallOn t f V) (l : ℕ) :
    SmallOn t (fun w y => w.N^l • f w y) V := by
  intro d
  obtain ⟨C,hC⟩ := h (d+l)
  refine ⟨C,hC.mono ?_⟩
  intro i hi y hy
  rw [norm_smul,Real.norm_of_nonneg (pow_pos (t.pt i).pos _).le]
  exact restore_bound l d _ (norm_nonneg _) (hi y hy)

theorem negligible_restore (l : ℕ) (t : Track J)
    (h : Negligible t.h (fun i => ((t.pt i).N^l)⁻¹ • z i)) :
    Negligible t.h z := by
  have hh := negligible_scale (t := t) h l
  have he : (fun i => (t.pt i).N^l • (((t.pt i).N^l)⁻¹ • z i)) = z :=
    funext fun i => smul_inv_smul₀ (pow_pos (t.pt i).pos _).ne' _
  rwa [he] at hh

#print axioms restore_bound
#print axioms wf_scale
#print axioms negligible_restore
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
