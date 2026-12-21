import Helmholtz.P1S6Transport

/-! Section 6. The half-turn defect of a true compactly cut off field. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def travel (t : ℝ) (w : ℝ × ℝ → ℂ) (z : ℝ × ℝ) := w (z.1+t,z.2)
def flipY (w : ℝ × ℝ → ℂ) (z : ℝ × ℝ) := w (z.1,-z.2)
def delta (q : ℝ) (w : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :=
  flipY (travel π w) z - phase q * w z

variable {w : ℝ × ℝ → ℂ} {q : ℝ} {m : ℕ}

theorem Patch.travel_patch (hw : Patch w) (t : ℝ) : Patch (travel t w) := by
  refine ⟨hw.smooth.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport w) from hw.compact).image
      ((continuous_fst.sub (continuous_const (y:=t))).prodMk continuous_snd))
  exact fun z hz => ⟨(z.1+t,z.2),subset_tsupport _ hz,by simp⟩

theorem Patch.flip_patch (hw : Patch w) : Patch (flipY w) := by
  refine ⟨hw.smooth.comp (contDiff_fst.prodMk contDiff_snd.neg),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport w) from hw.compact).image
      (continuous_fst.prodMk continuous_snd.neg))
  exact fun z hz => ⟨(z.1,-z.2),subset_tsupport _ hz,by simp⟩

theorem Patch.delta_patch (hw : Patch w) (q : ℝ) : Patch (delta q w) := by
  have hs := (hw.travel_patch π).flip_patch
  exact ⟨hs.smooth.sub (contDiff_const.mul hw.smooth),hs.compact.sub hw.compact.mul_left⟩

theorem moment_flip (f : ℝ → ℂ) (q : ℝ) (m : ℕ) :
    moment (fun y => f (-y)) (mode q m) = (-1:ℂ)^m * moment f (mode q m) := by
  unfold moment
  rw [← integral_neg_eq_self (fun y => f (-y) * (mode q m y:ℂ)) volume]
  simp only [neg_neg,mode,ladder_parity,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one]
  simp_rw [mul_left_comm (f _) ((-1:ℂ)^m),integral_const_mul]

theorem moment_scale (f : ℝ → ℂ) (e : ℝ → ℝ) (c : ℂ) :
    moment (fun y => c*f y) e = c * moment f e := by
  unfold moment
  simp_rw [mul_assoc,integral_const_mul]

theorem Patch.modal_delta (hw : Patch w) (q : ℝ) (m : ℕ) :
    modal (mode q m) (delta q w) =
      fun x => (-1:ℂ)^m * defect (q-m) (modal (mode q m) w) x := by
  have he : Continuous (mode q m) := (ladder_smooth _ _).continuous
  funext x
  have hs := (hw.travel_patch π).flip_patch.lineY x
  have hc : Test (fun y => phase q * w (x,y)) :=
    ((hw.weight (v:=fun _ => phase q) contDiff_const).lineY x)
  unfold modal delta
  rw [hs.moment_sub hc he, moment_scale,defect]
  unfold flipY travel
  rw [moment_flip (fun y => w (x+π,y)),mul_sub,← mul_assoc,phase_mode]

#print axioms Patch.travel_patch
#print axioms Patch.flip_patch
#print axioms Patch.delta_patch
#print axioms moment_flip
#print axioms moment_scale
#print axioms Patch.modal_delta
end Helmholtz.Instability.P1Strip
