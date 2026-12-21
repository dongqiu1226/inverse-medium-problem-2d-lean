import HourFPairing
import Helmholtz.P1S6WignerSupport

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace

variable {a : Slice ℂ} {A : Op ℂ LocalOp} {t : ℝ}

variable {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ}

/-! §6.3. The cutoff does not preserve compact momentum support. Transfer
the cutoff onto the test window before exchanging the two integrals. -/

theorem smooth_mask (hk : Realizes volume (density χ) K) (ht : 0 < t)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    SymbolSequence (fun _ => 1) (fun _ => K t a) := by
  have h := smooth_sequence ha hc
  rw [show K t a = avg volume (density χ) t a from mask_apply hk h unit_weight t 0]
  exact avg_bounded (f:=fun _ => a) (t:=fun _ => t) (T:=t)
    h unit_weight (density_ok χ) (fun _ => ht) (fun _ => le_rfl)

theorem smooth_atom_cut (hk : Realizes volume (density χ) K) (ht : 0 < t)
    (ha : Continuous a) (hc : HasCompactSupport a) (x y : ℂ) :
    atom t (K t a) x y = (shield χ (y-x):ℂ) * atom t a x y := by
  obtain ⟨x₀,h⟩ := ha.norm.exists_forall_ge_of_hasCompactSupport hc.norm
  apply atom_cut χ hk ha ⟨‖a x₀‖,h⟩ ht x y
  apply (ha.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_snd)
  intro ξ hξ
  exact ⟨(mid x y,ξ),subset_tsupport a hξ,rfl⟩

theorem smooth_mask_cont (hk : Realizes volume (density χ) K) (ht : 0 < t)
    (ha : Continuous a) (hc : HasCompactSupport a) :
    Continuous (Function.uncurry (weylKernel t (K t a))) := by
  change Continuous ((fun _ : ℂ × ℂ => normalization t) • Function.uncurry (atom t (K t a)))
  apply continuous_const.smul
  have he : Function.uncurry (atom t (K t a)) =
      fun p : ℂ × ℂ => (shield χ (p.2-p.1):ℂ) * atom t a p.1 p.2 :=
    funext fun p => smooth_atom_cut hk ht ha hc p.1 p.2
  rw [he]
  exact (Complex.continuous_ofReal.comp
    ((shield_cont χ).continuous.comp (continuous_snd.sub continuous_fst))).mul
    (atom_continuous ha hc t)

theorem smooth_transpose (hk : Realizes volume (density χ) K) (ht : 0 < t)
    (ha : SymbolSequence (fun _ => 1) (fun _ => a)) (f g : CompactTest) (z : ℂ) :
    (∫ ξ, (K t a (z,ξ):ℂ) * wigner f g z t ξ) =
    ∫ ξ, (a (z,ξ):ℂ) * (∫ y, (shield χ y:ℂ) * (plane t y ξ * window f g z y)) := by
  obtain ⟨C,hC⟩ := global_bound (f:=fun _ => a) ha unit_weight.range
  have hφ : Continuous (density χ) := Complex.continuous_re.comp (Cutoff.kernel χ).continuous
  have hs : Continuous (fun ξ => a (z,ξ)) := (ha.1 0).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨hw,hw'⟩ := wigner_summable f g z ht
  have he := transpose_average hφ (density_ok χ).integrable hs (fun ξ => hC 0 (z,ξ)) hw hw' t
  have hi : Integrable (window f g z) :=
    (window_smooth f g z).continuous.integrable_of_hasCompactSupport (window_compact f g z)
  simp only [wigner,shield_transform ht hi] at he
  rw [show K t a = avg volume (density χ) t a from mask_apply hk ha unit_weight t 0]
  simpa only [wigner,avg,P1Flow.Cutoff.shift,Prod.mk_sub_mk,sub_zero,smul_eq_mul] using he

theorem smooth_wigner_cut (hk : Realizes volume (density χ) K) (ht : 0 < t)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (f g : CompactTest) (z : ℂ) :
    (∫ ξ, (K t a (z,ξ):ℂ) * wigner f g z t ξ) =
      ∫ y, atom t (K t a) (z-(2:ℝ)⁻¹ • y) (z+(2:ℝ)⁻¹ • y) * window f g z y := by
  rw [smooth_transpose hk ht (smooth_sequence ha hc)]
  let F := fun ξ y : ℂ => (a (z,ξ):ℂ) * ((shield χ y:ℂ) * (plane t y ξ * window f g z y))
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hχ := (shield_cont χ).continuous
    have hw := (window_smooth f g z).continuous
    have hcont : Continuous (Function.uncurry F) := by
      have hz : Continuous (fun p : ℂ × ℂ => (z,p.1)) := continuous_const.prodMk continuous_fst
      have hp : Continuous (fun p : ℂ × ℂ => plane t p.2 p.1) := by unfold plane osc; fun_prop
      have hy : Continuous (@Prod.snd ℂ ℂ) := continuous_snd
      exact (Complex.continuous_ofReal.comp (ha.continuous.comp hz)).mul
        ((Complex.continuous_ofReal.comp (hχ.comp hy)).mul (hp.mul (hw.comp hy)))
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      ((hc.isCompact.image continuous_snd).prod (window_compact f g z).isCompact)
    rintro ⟨ξ,y⟩ h
    change (a (z,ξ):ℂ)*((shield χ y:ℂ) * (plane t y ξ * window f g z y)) ≠ 0 at h
    refine ⟨⟨(z,ξ),subset_tsupport a ?_,rfl⟩,subset_tsupport _ (right_ne_zero_of_mul
      (right_ne_zero_of_mul (right_ne_zero_of_mul h)))⟩
    exact fun he => left_ne_zero_of_mul h (by rw [he,Complex.ofReal_zero])
  simp only [← integral_const_mul]
  change (∫ ξ, ∫ y, F ξ y) = _
  rw [integral_integral_swap hF]
  apply integral_congr_ae
  filter_upwards with y
  rw [smooth_atom_cut hk ht ha.continuous hc,atom,(midpoint_pair z y).1,
    (midpoint_pair z y).2,← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold F
  ring

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
