import BandsMain
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Real SchwartzMap ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option maxHeartbeats 1600000

/-- Only the ordinary Cauchy formula for a scalar almost analytic extension. -/
def SimpleGreen :=
  ∀ f : 𝓢(ℝ,ℂ), HasCompactSupport (f : ℝ → ℂ) → ∀ E : ℕ, 0 < E →
    ∃ R ≥ (1:ℝ), ∃ μ : Measure (Zone R), IsFiniteMeasure μ ∧
    ∃ wei : Zone R → ℂ, Continuous wei ∧ ∃ C > (0:ℝ),
    (∀ z, ‖wei z‖ ≤ C * |(z:ℂ).im|^E) ∧
    ∀ t : ℝ, (∫ z, wei z / ((z:ℂ) - t) ∂μ) = f t

namespace GreenJets
variable {R C : ℝ} {E : ℕ} {μ : Measure (Zone R)} [IsFiniteMeasure μ]
  {w : Zone R → ℂ}

def term (w : Zone R → ℂ) (l p : ℕ) (t : ℝ) (z : Zone R) :=
  w z * poleKernel (z:ℂ) l p (t:ℂ)

theorem dist (z : Zone R) (t : ℝ) : |(z:ℂ).im| ≤ ‖(z:ℂ)-t‖ := by
  simpa using Complex.abs_im_le_norm ((z:ℂ)-t)

theorem nz (z : Zone R) (t : ℝ) : (z:ℂ)-t ≠ 0 :=
  norm_pos_iff.mp (z.property.2.1.trans_le (dist z t))

theorem bound (_hr : 1 ≤ R) (hc : 0 < C)
    (hw : ∀ z, ‖w z‖ ≤ C * |(z:ℂ).im|^E)
    (l p : ℕ) (hp : p < E) (t : ℝ) (z : Zone R) :
    ‖term w l p t z‖ ≤ C * R^l := by
  have hi := z.property.2.1
  have h := (pow_le_pow_of_le_one hi.le z.property.2.2 (show p+1 ≤ E from hp)).trans
    (pow_le_pow_left₀ hi.le (dist z t) (p+1))
  rw [term,poleKernel,norm_mul,norm_div,norm_pow,norm_pow,← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos (hi.trans_le (dist z t)) _)).mpr
  calc
    _ ≤ (C * ‖(z:ℂ)-t‖^(p+1)) * R^l :=
      mul_le_mul ((hw z).trans (mul_le_mul_of_nonneg_left h hc.le))
        (pow_le_pow_left₀ (norm_nonneg _) z.property.1 _) (by positivity) (by positivity)
    _ = _ := by ring

theorem cont (hw : Continuous w) (l p : ℕ) (t : ℝ) : Continuous (term w l p t) :=
  hw.mul ((continuous_subtype_val.pow l).div
    ((continuous_subtype_val.sub continuous_const).pow _) fun z => pow_ne_zero _ (nz z t))

theorem jets (hr : 1 ≤ R) (hc : 0 < C) (cw : Continuous w)
    (hw : ∀ z, ‖w z‖ ≤ C * |(z:ℂ).im|^E)
    (l p : ℕ) (hp : p+1 < E) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, term w l p s z ∂μ)
      (((p+1:ℕ):ℂ) * ∫ z, term w l (p+1) t z ∂μ) t := by
  let a : ℂ := (p+1:ℕ)
  have hi : Integrable (term w l p t) μ :=
    (integrable_const (C * R^l)).mono' (cont cw l p t).aestronglyMeasurable
      (Eventually.of_forall (bound hr hc hw l p (by omega) t))
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := term w l p) (F' := fun s z => a * term w l (p+1) s z)
    (bound := fun _ => ‖a‖ * (C * R^l)) (s := Set.univ) (μ := μ) univ_mem
    (Eventually.of_forall fun s => (cont cw l p s).aestronglyMeasurable) hi
    (continuous_const.mul (cont cw l (p+1) t)).aestronglyMeasurable
    (Eventually.of_forall fun z s _ => ?_) (integrable_const _)
    (Eventually.of_forall fun z s _ => ?_)).2
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bound hr hc hw _ _ hp s z) (norm_nonneg _)
  · have h := (poleKernel_deriv (z:ℂ) (s:ℂ) l p (nz z s)).comp_ofReal.const_mul (w z)
    unfold term
    rw [mul_left_comm a]
    exact h

theorem moments (hr : 1 ≤ R) (hc : 0 < C) (cw : Continuous w)
    (hw : ∀ z, ‖w z‖ ≤ C * |(z:ℂ).im|^E) (he : 0 < E)
    (f : ℝ → ℂ) (hf : HasCompactSupport f)
    (h : ∀ t : ℝ, (∫ z, w z / ((z:ℂ) - t) ∂μ) = f t) (l : ℕ) (t : ℝ) :
    (∫ z, term w l 0 t z ∂μ) = (t:ℂ)^l * f t := by
  induction l generalizing t with
  | zero => simpa [term,poleKernel,div_eq_mul_inv] using h t
  | succ l ih =>
    have hi (l : ℕ) (s : ℝ) : Integrable (term w l 0 s) μ :=
      (integrable_const (C * R^l)).mono' (cont cw l 0 s).aestronglyMeasurable
        (Eventually.of_forall (bound hr hc hw l 0 he s))
    have recu (s : ℝ) :
        (∫ z, term w (l+1) 0 s z ∂μ) - (s:ℂ) * ((s:ℂ)^l * f s) =
        ∫ z, w z * (z:ℂ)^l ∂μ := by
      rw [← ih,← integral_const_mul,← integral_sub (hi _ _) ((hi _ _).const_mul _)]
      apply integral_congr_ae
      filter_upwards with z
      simp only [term,poleKernel,pow_succ]
      field_simp [nz z s]
      <;> ring
    have ht : Tendsto (fun n : ℕ => ∫ z, term w (l+1) 0 n z ∂μ) atTop (𝓝 0) := by
      rw [← integral_zero (μ := μ) (G := ℂ)]
      refine tendsto_integral_of_dominated_convergence (fun _ => C * R^(l+1))
        (fun n => (hi _ _).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall (bound hr hc hw _ 0 he _))
        (Eventually.of_forall fun z => ?_)
      have hd : Tendsto (fun n : ℕ => ‖(z:ℂ) - ((n:ℝ):ℂ)‖) atTop atTop := by
        refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ) - ‖(z:ℂ)‖) ?_
          (tendsto_atTop.2 fun b => by
            filter_upwards [tendsto_natCast_atTop_atTop.eventually
              (eventually_ge_atTop (b + ‖(z:ℂ)‖))] with n hn
            exact le_sub_iff_add_le.mpr hn)
        intro n
        simpa [norm_sub_rev (z:ℂ)] using norm_sub_norm_le (((n:ℝ):ℂ)) (z:ℂ)
      have hz := tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hd)
      simpa [term,poleKernel,div_eq_mul_inv,Function.comp_def] using
        ((hz.const_mul ((z:ℂ)^(l+1))).const_mul (w z))
    obtain ⟨B,hB⟩ := hf.isCompact.isBounded.exists_norm_le
    have hm : (∫ z, w z * (z:ℂ)^l ∂μ) = 0 := by
      refine tendsto_nhds_unique (f := fun n : ℕ => ∫ z, w z * (z:ℂ)^l ∂μ)
        (l := atTop) tendsto_const_nhds ?_
      apply ht.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B)] with n hn
      have hf0 : f n = 0 := by
        by_contra hne
        exact hn.not_ge (by simpa using hB n (subset_tsupport _ hne))
      simpa [hf0] using recu n
    rw [sub_eq_zero.mp ((recu t).trans hm),pow_succ]
    ring
end GreenJets

theorem SimpleGreen.scalar (g : SimpleGreen) : ScalarGreen := by
  intro f hf E he
  obtain ⟨R,hr,μ,hμ,w,cw,C,hc,hw,h⟩ := g f hf E he
  let _ := hμ
  refine ⟨R,hr,μ,hμ,w,cw,C,hc,hw,?_⟩
  intro l p hp t
  change (∫ z, GreenJets.term w l p t z ∂μ) = _
  induction p generalizing t with
  | zero => simpa using GreenJets.moments hr hc cw hw he f hf h l t
  | succ p ih =>
    have hfac : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
    have heq : iteratedDeriv p (fun s : ℝ => (s:ℂ)^l * f s) =
        fun s => (p.factorial : ℂ) * ∫ z, GreenJets.term w l p s z ∂μ := by
      funext s
      rw [ih (by omega) s]
      field_simp [hfac]
    rw [iteratedDeriv_succ,heq,((GreenJets.jets hr hc cw hw l p hp t).const_mul
      (p.factorial : ℂ)).deriv,Nat.factorial_succ,Nat.cast_mul]
    field_simp [hfac]
    <;> ring
#print axioms SimpleGreen.scalar
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end

