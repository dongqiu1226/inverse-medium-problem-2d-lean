import NextB

/- main.tex 2136–2144, j=1. A chord meets the scaled bump only
in a short interval around its midpoint. After fixing one endpoint,
the other lies in two short arcs. Both bounds are in arc length. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Helmholtz.Data Set MeasureTheory Filter
open Helmholtz.P1ChordArea (Pair)
open Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Concentration.Lines.Endpoint (circlePoint circlePoint_norm)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Interfaces.RayForms (boundary_finite)
open scoped Real ENNReal
set_option maxHeartbeats 2000000

def antipodal (B N : ℝ) : Set Pair :=
  {x | ‖circlePoint B x.1 + circlePoint B x.2‖ ≤ 2/N}

variable {B N : ℝ}

theorem antipodal_measurable (hB : 0 < B) (N : ℝ) :
    MeasurableSet (antipodal B N) := by
  have hc : Continuous (circlePoint B) := by
    refine LipschitzWith.continuous (K:=1) ?_
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simpa [dist_eq_norm,Real.norm_eq_abs] using arc_distance hB x y
  exact (isClosed_le ((hc.comp continuous_fst).add (hc.comp continuous_snd)).norm
    continuous_const).measurableSet

theorem antipodal_half (hB : 0 < B) (hN : 0 < N) (x : ℝ) (i : Bool) :
    volume {y | halfChart i B y ∧ (x,y) ∈ antipodal B N} ≤
      ENNReal.ofReal (4*π/N) := by
  let s := {y | halfChart i B y ∧ (x,y) ∈ antipodal B N}
  change volume s ≤ _
  rcases s.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · simp [he]
  have sub : s ⊆ Icc (z-2*π/N) (z+2*π/N) := by
    intro y hy
    have h := norm_sub_le (circlePoint B x + circlePoint B y)
      (circlePoint B x + circlePoint B z)
    rw [add_sub_add_left_eq_sub] at h
    have ht := (half_inverse hB hy.1 hz.1).trans
      (mul_le_mul_of_nonneg_left (h.trans (add_le_add hy.2 hz.2)) (by positivity))
    rw [show π/2*(2/N+2/N) = 2*π/N by ring] at ht
    rw [abs_le] at ht
    exact ⟨by linarith,by linarith⟩
  refine (measure_mono sub).trans ?_
  rw [Real.volume_Icc]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem antipodal_mass (hB : 0 < B) (hN : 0 < N) :
    (observedMeasure B).real (antipodal B N) ≤ (16*π^2*B)/N := by
  let I := Ico (0:ℝ) (2*π*B)
  let s := antipodal B N ∩ (I ×ˢ I)
  have hm : MeasurableSet s := (antipodal_measurable hB N).inter
    (measurableSet_Ico.prod measurableSet_Ico)
  have hsec (x : ℝ) : volume (Prod.mk x ⁻¹' s) ≤
      I.indicator (fun _ => ENNReal.ofReal (8*π/N)) x := by
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx]
      have sub : Prod.mk x ⁻¹' s ⊆
          {y | halfChart true B y ∧ (x,y) ∈ antipodal B N} ∪
          {y | halfChart false B y ∧ (x,y) ∈ antipodal B N} := by
        intro y hy
        have hy' : y ∈ I := hy.2.2
        obtain ⟨i,hi⟩ := half_exists (R:=B) (s:=y)
          ⟨div_nonneg hy'.1 hB.le,(div_le_iff₀ hB).mpr hy'.2.le⟩
        cases i
        · exact Or.inr ⟨hi,hy.1⟩
        · exact Or.inl ⟨hi,hy.1⟩
      refine (measure_mono sub).trans ((measure_union_le _ _).trans
        ((add_le_add (antipodal_half hB hN x true) (antipodal_half hB hN x false)).trans ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    · have he : Prod.mk x ⁻¹' s = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hy => hx hy.2.1
      simp [he,hx]
  have hv : volume s ≤ ENNReal.ofReal (16*π^2*B/N) := by
    rw [Measure.volume_eq_prod,Measure.prod_apply hm]
    refine (lintegral_mono hsec).trans ?_
    rw [lintegral_indicator measurableSet_Ico,setLIntegral_const,Real.volume_Ico,sub_zero,
      ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have ha : observedMeasure B (antipodal B N) ≤ volume s := by
    refine (Measure.restrict_le_self (μ:=boundaryMeasure B) (s:=observedChords B) (antipodal B N)).trans ?_
    exact le_of_eq (Measure.restrict_apply (μ:=volume) (s:=I ×ˢ I) (antipodal_measurable hB N))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ha.trans hv)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem midpoint_support (hB : 0 < B) (hN : 0 < N) (x : Pair)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hne : localized N ((1-t) • circlePoint B x.1 + t • circlePoint B x.2) ≠ 0) :
    x ∈ antipodal B N ∧ |t-1/2| ≤ 1/(2*B*N) := by
  let p := circlePoint B x.1
  let q := circlePoint B x.2
  let z := (1-t) • p + t • q
  have hp : ‖p‖ = B := circlePoint_norm hB _
  have hq : ‖q‖ = B := circlePoint_norm hB _
  have small : ‖z‖ < (1/2)/N := by
    apply (lt_div_iff₀ hN).mpr
    by_contra! hh
    exact hne (profile_off (z:=N • z) (by rw [norm_smul,Real.norm_of_nonneg hN.le,mul_comm]; exact hh))
  have rev := abs_norm_sub_norm_le ((1-t) • p) (-(t • q))
  rw [norm_neg,norm_smul,norm_smul,hp,hq,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
    Real.norm_of_nonneg ht.1.le,sub_neg_eq_add] at rev
  have hs : |t-1/2| * (2*B) ≤ ‖z‖ := by
    rw [← abs_of_pos (show 0 < 2*B by positivity),←abs_mul,←abs_neg,
      show -((t-1/2)*(2*B)) = (1-t)*B-t*B by ring]
    exact rev
  constructor
  · have d : ‖q-p‖ ≤ 2*B := (norm_sub_le _ _).trans (by rw [hp,hq];linarith)
    have hmid : p+q = (2:ℝ) • (z - (t-1/2) • (q-p)) := by unfold z; module
    change ‖p+q‖ ≤ 2/N
    rw [hmid,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left d (abs_nonneg (t-1/2)),
      show 2/N = 4*((1/2)/N) by ring]
  · rw [le_div_iff₀ (by positivity : 0 < 2*B*N),←mul_assoc]
    exact ((le_div_iff₀ hN).mp (hs.trans small.le)).trans (by norm_num)

theorem localized_line (hB : 0 < B) (hN : 0 < N) {a m : ℝ} (ha : 0 < a) (x : Pair) :
    |chordTerm B N m a (localized N) x| ≤
      2*a*N^(-(m+1))*(antipodal B N).indicator (fun _ => (1:ℝ)) x := by
  let p := circlePoint B x.1
  let q := circlePoint B x.2
  let f := fun t : ℝ => localized N ((1-t) • p + t • q)
  let r := 1/(2*B*N)
  let I := Icc (1/2-r) (1/2+r)
  change |a*N^(-m)*‖q-p‖*(∫ t in (0:ℝ)..1, f t)| ≤ _
  rw [intervalIntegral.integral_of_le zero_le_one]
  by_cases hx : x ∈ antipodal B N
  · rw [indicator_of_mem hx,mul_one]
    have hi : Integrable (I.indicator (fun _ => (1:ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
    have upper : |∫ t in Ioc (0:ℝ) 1, f t| ≤ 1/(B*N) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        by_cases hf : f t = 0
        · rw [hf,norm_zero]; exact indicator_nonneg (fun _ _ => zero_le_one) _
        have h := (midpoint_support hB hN x ht hf).2
        have hI : t ∈ I := by rw [abs_le] at h; unfold I r; constructor <;> linarith
        rw [indicator_of_mem hI,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f t from profile.nonneg)]
        exact profile.le_one
      · refine (setIntegral_le_integral hi (Eventually.of_forall fun _ =>
          indicator_nonneg (fun _ _ => zero_le_one) _)).trans ?_
        rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one]
        rw [Real.volume_real_Icc_of_le (by unfold r; linarith [show 0 < 1/(2*B*N) by positivity])]
        unfold r
        exact le_of_eq (by field_simp <;> ring)
    have d : ‖q-p‖ ≤ 2*B := (norm_sub_le _ _).trans (by
      unfold p q; rw [circlePoint_norm hB,circlePoint_norm hB];linarith)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ a*N^(-m)*‖q-p‖)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left d (by positivity)) upper
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [show -(m+1) = -m+(-1) by ring,Real.rpow_add hN,Real.rpow_neg_one]
    field_simp
    <;> ring
  · have he : ∫ t in Ioc (0:ℝ) 1, f t = 0 := by
      have hz : EqOn f (fun _ => 0) (Ioc (0:ℝ) 1) :=
        fun t ht => Classical.byContradiction fun hf => hx (midpoint_support hB hN x ht hf).1
      rw [setIntegral_congr_fun measurableSet_Ioc hz]
      simp
    simp [indicator_of_notMem hx,he]

def localizedProfile (hB : 0 < B) (hN : 0 < N) {a m C D : ℝ} (ha : 0 < a)
    {u v : Helmholtz.Data.Medium} (hD : 0 ≤ D)
    (size : max (twoSize u) (twoSize v) ≤ C*a*N^(2-m))
    (shift : ∀ᵐ x ∂observedMeasure B, |(arcDistance B u x - arcDistance B v x) -
      chordTerm B N m a (localized N) x| ≤ D*N^(2-2*m))
    (lineCost : 128*π^2*B ≤ C^2)
    (shiftCost : 2*D^2*(observedMeasure B).real univ ≤ C^2) :
    ChordProfile B N m 1 a C (localized N) u v := by
  letI : IsFiniteMeasure (boundaryMeasure B) := boundary_finite B
  have hf : observedMeasure B (antipodal B N) ≠ ⊤ := by
    unfold observedMeasure
    exact measure_ne_top _ _
  obtain ⟨hi,he⟩ := envelope_of_set (antipodal_measurable hB N) hf
  exact ⟨(antipodal B N).indicator (fun _ => 1),2,D,16*π^2*B,by norm_num,hD,by positivity,
    size,Eventually.of_forall (localized_line hB hN ha),shift,hi,
    he.le.trans (antipodal_mass hB hN),by linarith,shiftCost⟩
end Helmholtz.P1S5Flow.Perturb
end
