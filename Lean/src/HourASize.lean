import HourAField

/-!
The exterior estimate will be iterated on a small finite list of
spatial tests. These elementary L² facts keep all representatives
fixed across Fourier inversion and multiplication.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Filter FourierTransform
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open scoped Real

abbrev Function2 := Plane → ℂ

def Size (f : Function2) (C : ℝ) :=
  ∃ v : Signal, (v : Function2) =ᵐ[volume] f ∧ ‖v‖ ≤ C

def amt (f : Function2) := Real.sqrt (∫ x, ‖f x‖^2)

def Regular (f : Function2) := Continuous f ∧ Integrable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

variable {f g : Function2} {A B C : ℝ}

theorem amount {v : Signal} (hv : (v : Function2) =ᵐ[volume] f) : amt f = ‖v‖ := by
  unfold amt
  rw [← Real.sqrt_sq (norm_nonneg v),signal_energy]
  congr 1
  exact integral_congr_ae (by filter_upwards [hv] with x hx; rw [hx])

theorem size_of_integral (hc : Continuous f) (hi : Integrable (fun x => ‖f x‖^2))
    (ha : 0 ≤ A) (hh : (∫ x, ‖f x‖^2) ≤ A^2) : Size f A := by
  have hm := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr hi
  refine ⟨hm.toLp f,hm.coeFn_toLp,?_⟩
  rw [← amount hm.coeFn_toLp,amt]
  exact Real.sqrt_le_iff.mpr ⟨ha,hh⟩

theorem Regular.mem (hf : Regular f) : Size f (amt f) := by
  obtain ⟨hc,hi,C,hB⟩ := hf
  have hl : Integrable (fun x => ‖f x‖^2) := by
    refine (hi.norm.mul_const C).mono_nonneg (hc.aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards with x
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
  exact size_of_integral hc hl (Real.sqrt_nonneg _) (Real.sq_sqrt
    (integral_nonneg fun _ => sq_nonneg _)).ge

theorem Regular.compact (hc : Continuous f) (hs : HasCompactSupport f) : Regular f := by
  obtain ⟨C,hC⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc,hc.integrable_of_hasCompactSupport hs,max C 0,?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact le_max_right _ _

theorem Regular.sub (hf : Regular f) (hg : Regular g) : Regular (f-g) := by
  obtain ⟨hc,hi,C,hB⟩ := hf
  obtain ⟨hc',hi',D,hD⟩ := hg
  exact ⟨hc.sub hc',hi.sub hi',C+D,fun x =>
    (norm_sub_le _ _).trans (add_le_add (hB x) (hD x))⟩

theorem Regular.product (hf : Regular f) (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ B) :
    Regular (g*f) := by
  obtain ⟨h,hi,C,hB⟩ := hf
  refine ⟨hc.mul h,?_,B*C,?_⟩
  · refine (hi.norm.const_mul B).mono' (hc.mul h).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  · intro x
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hb x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hb x))

theorem Regular.fourier (hf : Regular f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ Plane)
    Real.continuous_fourierChar continuous_inner hf.2.1

namespace Size

theorem nonneg (hf : Size f A) : 0 ≤ A := by
  obtain ⟨v,_,hb⟩ := hf
  exact (norm_nonneg _).trans hb

theorem exact_bound (hf : Size f A) : amt f ≤ A := by
  obtain ⟨v,hv,hb⟩ := hf
  rwa [amount hv]

theorem square (hf : Size f A) :
    Integrable (fun x => ‖f x‖^2) ∧ (∫ x, ‖f x‖^2) ≤ A^2 := by
  obtain ⟨v,hv,hb⟩ := hf
  have he : (fun x => ‖v x‖^2) =ᵐ[volume] fun x => ‖f x‖^2 := by
    filter_upwards [hv] with x hx
    rw [hx]
  refine ⟨(Lp.memLp v).norm.integrable_sq.congr he,?_⟩
  rw [← integral_congr_ae he,← signal_energy]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem enlarge (hf : Size f A) (h : A ≤ B) : Size f B := by
  obtain ⟨v,hv,hb⟩ := hf
  exact ⟨v,hv,hb.trans h⟩

theorem add (hf : Size f A) (hg : Size g B) : Size (f+g) (A+B) := by
  obtain ⟨u,hu,hb⟩ := hf
  obtain ⟨v,hv,hc⟩ := hg
  refine ⟨u+v,(Lp.coeFn_add u v).trans ?_,(norm_add_le _ _).trans (add_le_add hb hc)⟩
  filter_upwards [hu,hv] with x hx hy
  simp only [Pi.add_apply,hx,hy]

theorem sub (hf : Size f A) (hg : Size g B) : Size (f-g) (A+B) := by
  obtain ⟨u,hu,hb⟩ := hf
  obtain ⟨v,hv,hc⟩ := hg
  refine ⟨u-v,(Lp.coeFn_sub u v).trans ?_,(norm_sub_le _ _).trans (add_le_add hb hc)⟩
  filter_upwards [hu,hv] with x hx hy
  simp only [Pi.sub_apply,hx,hy]

theorem scale (hf : Size f A) (hc : Continuous g) (hb : 0 ≤ B)
    (he : ∀ x, ‖g x‖ ≤ B*‖f x‖) : Size g (B*A) := by
  have ha := hf.nonneg
  obtain ⟨hi,hn⟩ := hf.square
  have hm (x) : ‖g x‖^2 ≤ B^2*‖f x‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (he x) 2
  have hi' := hi.const_mul (B^2)
  have hg : Integrable (fun x => ‖g x‖^2) :=
    hi'.mono_nonneg (hc.aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hm)
  refine size_of_integral hc hg (by positivity) ((integral_mono hg hi' hm).trans ?_)
  rw [integral_const_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)

theorem mono (hf : Size f A) (hc : Continuous g) (he : ∀ x, ‖g x‖ ≤ ‖f x‖) : Size g A :=
  by simpa only [one_mul] using hf.scale hc zero_le_one (by simpa only [one_mul] using he)

theorem fft (hf : Size f A) (hi : Integrable f) : Size (𝓕 f) A := by
  obtain ⟨v,hv,hb⟩ := hf
  refine ⟨𝓕 v,?_,by rwa [Lp.norm_fourier_eq]⟩
  filter_upwards [fourier_ae v (hi.congr hv.symm)] with ξ hξ
  exact hξ.trans (Real.fourier_congr_ae hv ξ)

theorem back (hf : Size (𝓕 f) A) (hr : Regular f) : Size f A := by
  have he := fourier_energy hr.2.1 hr.mem.square.1
  exact size_of_integral hr.1 hr.mem.square.1 hf.nonneg (he.2.trans_le hf.square.2)

end Size
end Helmholtz.Nontrapping.ShellGain.Elliptic
end
