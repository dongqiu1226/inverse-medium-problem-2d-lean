import Helmholtz.P1S5Circle

/-!
Class C. Lemma 5.9, source/main.tex 3050–3063.
Translation by π commutes with the concrete Fourier projections. The
missing constant coefficient vanishes by antiperiodicity.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real
open scoped Classical
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1250000

theorem wave_zero {f : Wave} (he : ∀ l, fourierCoeff f l = 0) : f = 0 := by
  have hz : fourierCoeff f = 0 := funext he
  have hs : Summable (fourierCoeff f) := by rw [hz]; exact summable_zero
  have hu := hasSum_fourier_series_of_summable hs
  simp only [he,zero_smul] at hu
  exact hu.unique hasSum_zero

theorem wave_ext {f g : Wave} (he : ∀ l, fourierCoeff f l = fourierCoeff g l) : f = g := by
  apply sub_eq_zero.mp
  apply wave_zero
  intro l
  rw [coeff_sub,he,sub_self]

def shift (f : Wave) (u : Angle) : Wave := ⟨fun x => f (x+u),
  f.continuous.comp (continuous_id.add continuous_const)⟩

theorem fourier_shift (l : ℤ) (x u : Angle) :
    fourier l (x+u) = fourier l x * fourier l u := by
  rw [fourier_apply,zsmul_add,toCircle_add] <;> rfl

theorem shift_coeff (f : Wave) (u : Angle) (l : ℤ) :
    fourierCoeff (shift f u) l = fourier l u * fourierCoeff f l := by
  change (∫ x : Angle, fourier (-l) x * f (x+u) ∂haarAddCircle) =
    fourier l u * ∫ x : Angle, fourier (-l) x * f x ∂haarAddCircle
  rw [← integral_add_right_eq_self (fun x : Angle => fourier (-l) x * f x) u,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [fourier_shift]
  have he : fourier l u * fourier (-l) u = 1 := by
    rw [← fourier_add,add_neg_cancel,fourier_zero]
  linear_combination -fourier (-l) x * f (x+u) * he

def Odd (f : Wave) := ∀ θ : ℝ, asReal f (θ+π) = -asReal f θ

theorem odd_iff (f : Wave) : Odd f ↔ shift f (π:Angle) = -f := by
  constructor
  · intro h
    ext x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    have ht := h t
    rw [asReal,AddCircle.coe_add] at ht
    exact ht
  intro h θ
  have he := congrArg (fun g : Wave => g (θ:Angle)) h
  rw [asReal,AddCircle.coe_add]
  exact he

theorem Odd.spectrum {f : Wave} (hf : Odd f) (l : ℤ) :
    fourier l (π:Angle) * fourierCoeff f l = -fourierCoeff f l := by
  rw [← shift_coeff,(odd_iff _).mp hf]
  exact map_neg (extract l) f

theorem Odd.mean {f : Wave} (hf : Odd f) : fourierCoeff f 0 = 0 := by
  have h := hf.spectrum 0
  rw [fourier_zero,one_mul] at h
  linear_combination h / 2

theorem Odd.projected {f g : Wave} (hf : Odd f) (hg : Graph f g) (σ : Bool) :
    Odd (project σ f) := by
  apply (odd_iff _).mpr
  apply wave_ext
  intro l
  rw [shift_coeff,show fourierCoeff (-project σ f) l = -fourierCoeff (project σ f) l
    from map_neg (extract l) _]
  unfold project
  rw [proj_coeff (hg.sum σ)]
  split
  · exact hf.spectrum l
  simp

#print axioms wave_zero
#print axioms wave_ext
#print axioms fourier_shift
#print axioms shift_coeff
#print axioms odd_iff
#print axioms Odd.spectrum
#print axioms Odd.mean
#print axioms Odd.projected
end Helmholtz.P1S5Angular
end
