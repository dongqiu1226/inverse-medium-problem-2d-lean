import Helmholtz.P1S4TimeSymbol
import Helmholtz.P1S4Moment

/-! Lemma 4.2, C. A direct uniform L² bound in two dimensions.
Only three integrable momentum derivatives of every slice enter
the constant. This bound does not grow as h tends to zero. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Mask Helmholtz.P1S4Mode
open Helmholtz.P1Short Helmholtz.P1Fourier
open scoped Real ContDiff SchwartzMap ComplexConjugate
namespace Helmholtz.P1S4Test

variable {a : Pair → ℝ} {h D R : ℝ}

def physicalKernel (a : Pair → ℝ) (h : ℝ) (x y : Plane) :=
  row (fun ξ => (a (x,(2*π*h) • ξ):ℂ)) x y

def Cost (D : ℝ) := (2^(3:ℕ)*factor 3*D)*massZ

def Jets (a : Pair → ℝ) (D : ℝ) : Prop :=
  ∀ x : Plane, ∀ j ≤ 3,
    (∫ ξ : Plane, ‖iteratedFDeriv ℝ j (fun p => (a (x,p):ℂ)) ξ‖) ≤ D

theorem kernel_measurable (ha : Continuous a) (h : ℝ) :
    Measurable (Function.uncurry (physicalKernel a h)) := by
  have hc : Continuous (fun p : Pair × Plane => mode (p.1.1-p.1.2) p.2 *
      (a (p.1.1,(2*π*h) • p.2):ℂ)) :=
    (mode_continuous.comp ((continuous_fst.fst.sub continuous_fst.snd).prodMk
      continuous_snd)).mul (by fun_prop)
  exact (hc.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem kernel_rep (ha : Limited R a) (hh : 0 < h) (f : State) :
    ∀ᵐ x ∂volume, Integrable (fun y => physicalKernel a h x y * f y) ∧
      action h a f x = ∫ y, physicalKernel a h x y * f y := by
  filter_upwards [(ha.pure.realizes hh).acts f] with x hx
  let u := fixedRow (Function.curry a) h x
  have hi : (fun y => inner ℂ (u y) (f y)) =ᵐ[volume]
      fun y => physicalKernel a h x y * f y := by
    filter_upwards [ha.pure.fixed_ae hh x] with y hy
    change u y = conj (physicalKernel a h x y) at hy
    rw [hy,RCLike.inner_apply,starRingEnd_self_apply,mul_comm]
  exact ⟨(L2.integrable_inner (𝕜:=ℂ) u f).congr hi,
    hx.trans ((L2.inner_def _ _).trans (integral_congr_ae hi))⟩

theorem envelope_rev (h A : ℝ) (x y : Plane) : envelope h A (y-x) = envelope h A (x-y) := by
  simp only [envelope,weightZ,norm_smul,norm_sub_rev y x]

theorem kernel_bound (ha : Limited R a) (hh : 0 < h) (hd : 0 ≤ D) (hj : Jets a D)
    (x y : Plane) :
    ‖physicalKernel a h x y‖ ≤ envelope (2*π*h) (2^(3:ℕ)*factor 3*D) (x-y) := by
  let s := ha.pure.exchange.sectionAt x
  change ‖row (mask s h) x y‖ ≤ _
  rw [row_exact hh,norm_smul,Real.norm_of_nonneg (by positivity),← inv_pow,
    ← envelope_rev _ _ x y]
  have hp := spatial_to_fourier s 3 D hd (hj x) ((2*π*h)⁻¹ • (y-x))
  simp only [Nat.cast_ofNat] at hp
  rw [envelope,mul_assoc ((2*π*h)⁻¹^2)]
  exact mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2*π*h)⁻¹^2)

theorem action_bound (ha : Limited R a) (hh : 0 < h) (hd : 0 < D) (hj : Jets a D) :
    ‖action h a‖ ≤ Cost D := by
  have hc : 0 < 2^(3:ℕ)*factor 3*D := by unfold factor; positivity
  apply opNorm_le_bound _ (mul_pos hc space_mass).le
  intro u
  exact scaled_schur _ _ _ (by positivity : 0 < 2*π*h) hc
    (kernel_measurable ha.smooth.continuous h) (kernel_bound ha hh hd.le hj) (kernel_rep ha hh u)

theorem action_fixed (ha : Limited R a) :
    ∃ C : ℝ, 0 < C ∧ ∀ h > 0, ‖action h a‖ ≤ C := by
  obtain ⟨D,hD,hj⟩ := ha.pure.exchange.uniform_slices 3
  have hc : 0 < 2^(3:ℕ)*factor 3*(D+1) := by unfold factor; positivity
  exact ⟨_,mul_pos hc space_mass,fun _ hh => action_bound ha hh (by positivity)
    (fun x j hj' => (hj x j hj').trans (le_add_of_nonneg_right zero_le_one))⟩

#print axioms kernel_measurable
#print axioms kernel_rep
#print axioms envelope_rev
#print axioms kernel_bound
#print axioms action_bound
#print axioms action_fixed
end Helmholtz.P1S4Test
end

/-! Lemma 4.2, C. Uniform h-independent quantization of a compact
smooth family. The displayed hypothesis uses only the common
support and joint smoothness. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Momentum
open Helmholtz.P1Fourier Helmholtz.P1Short
open scoped Real ContDiff SchwartzMap
namespace Helmholtz.P1S4Test

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Pair → ℝ} {K : Set X} {R : ℝ}

def liftFamily (a : X → Pair → ℝ) (p : (X × Plane) × Plane) :=
  (a p.1.1 (p.1.2,p.2):ℂ)

theorem family_smooth (ha : ContDiff ℝ ∞ (Function.uncurry a)) :
    ContDiff ℝ ∞ (liftFamily a) :=
  Complex.ofRealCLM.contDiff.comp (ha.comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)))

theorem uniform_jets (hK : IsCompact K) (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (hs : ∀ p ∈ K, Limited R (a p)) :
    ∃ D : ℝ, 0 < D ∧ ∀ p ∈ K, Jets (a p) D := by
  let B := closedBall (0:Plane) R
  have hb : IsCompact B := isCompact_closedBall _ _
  have hj (j : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ p ∈ K, ∀ x : Plane,
      (∫ ξ : Plane, ‖iteratedFDeriv ℝ j (fun z => (a p (x,z):ℂ)) ξ‖) ≤ D := by
    let J := moment j (liftFamily a)
    have hc : Continuous J := continuous_iff_continuousAt.mpr fun z =>
      (smooth_moment ((family_smooth ha).contDiffAt (x:=z)) j).continuousAt
    obtain ⟨C,hC⟩ := ((hK.prod hb).prod hb).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨volume.real B * (|C|+1),by positivity,?_⟩
    intro p hp x
    let s := (hs p hp).pure.exchange.sectionAt x
    have h₁ : tsupport (s : Plane → ℂ) ⊆ B := by
      apply closure_minimal _ hb.isClosed
      intro z hz
      change (a p (x,z):ℂ) ≠ 0 at hz
      by_contra he
      have he' : R < ‖z‖ := by simpa [B,mem_closedBall] using he
      exact hz (by rw [(hs p hp).vanish _ (he'.trans_le (norm_snd_le (x,z))),Complex.ofReal_zero])
    by_cases hx : x ∈ B
    · exact compact_budget hb s h₁ j (fun z hz =>
        (hC ((p,x),z) ⟨⟨hp,hx⟩,hz⟩).trans
          ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    have he' : R < ‖x‖ := by simpa [B,mem_closedBall] using hx
    have he : (fun z => (a p (x,z):ℂ)) = (fun _ => 0) := by
      funext z
      rw [(hs p hp).vanish _ (he'.trans_le (norm_fst_le (x,z))),Complex.ofReal_zero]
    rw [he]
    simpa only [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,integral_zero] using
      (show 0 ≤ volume.real B * (|C|+1) by positivity)
  choose D hD hu using hj
  let E := ∑ j ∈ Finset.range 4, D j
  have he : 0 ≤ E := Finset.sum_nonneg fun j _ => hD j
  refine ⟨E+1,by positivity,fun p hp x j hj' => (hu j p hp x).trans ?_⟩
  exact (Finset.single_le_sum (f:=D) (s:=Finset.range 4) (fun i _ => hD i)
    (Finset.mem_range.mpr (show j < 4 by omega))).trans (le_add_of_nonneg_right zero_le_one)

theorem uniform_family (hK : IsCompact K) (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (hs : ∀ p ∈ K, Limited R (a p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ h > 0, ‖action h (a p)‖ ≤ C := by
  obtain ⟨D,hD,hj⟩ := uniform_jets hK ha hs
  have hc : 0 < 2^(3:ℕ)*factor 3*D := by unfold factor; positivity
  exact ⟨_,mul_pos hc space_mass,fun p hp _ hh => action_bound (hs p hp) hh hD (hj p hp)⟩

#print axioms family_smooth
#print axioms uniform_jets
#print axioms uniform_family
end Helmholtz.P1S4Test
end
