import HourADouble
import WFA1Wave
import HourDWeak
import CnLocalWeak
import CnWeakProduct

/-!
Test the distributional equation against χ(x) exp(−2πi x·ξ).
No spatial derivative of the solution is required. All derivatives
fall on the fixed spatial cutoff. This form permits iteration at the
level of individual angular columns.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Filter FourierTransform
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (scaled posPhase)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.LocalResolvent (equation lap)
open Helmholtz.Direct.Comparison (dx dx_smooth lap_dx zero_forcing)
open Helmholtz.HourD (direct_cyclic)
open Helmholtz.WFA1 (wave modulation lower trace₂ wave_lap direction)
open scoped Real ComplexConjugate ContDiff

variable {φ u : Function2} {n : Plane → ℝ} {k C h : ℝ}

def Test (φ : Function2) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

theorem Test.diff (ht : Test φ) (i : Fin 2) : Test (dx i φ) :=
  ⟨dx_smooth i ht.1,Helmholtz.HourD.dx_compact i ht.2⟩

theorem Test.laplacian (ht : Test φ) : Test (lap φ) := by
  have h₀ := (ht.diff 0).diff 0
  have h₁ := (ht.diff 1).diff 1
  rw [show lap φ = dx 0 (dx 0 φ) + dx 1 (dx 1 φ) from funext (lap_dx ht.1)]
  exact ⟨h₀.1.add h₁.1,h₀.2.add h₁.2⟩

theorem Test.cut (ht : Test φ) (hu : Continuous u) : Regular (φ*u) :=
  Regular.compact (ht.1.continuous.mul hu) ht.2.mul_right

theorem basis_component (p : Plane) (i : Fin 2) : inner ℝ p (basisVec i) = p i := by
  have he : basisVec i = EuclideanSpace.single i (1:ℝ) := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [basisVec,EuclideanSpace.single_apply]
  rw [he,EuclideanSpace.inner_single_right]
  simp

theorem expansion (p : Plane) : p = p 0 • basisVec 0 + p 1 • basisVec 1 := by
  ext j
  fin_cases j <;> simp [basisVec]

theorem square_sum (p : Plane) : ‖p‖^2 = p 0^2+p 1^2 := by
  simpa only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,pow_two] using
    (real_inner_self_eq_norm_sq p).symm

theorem plane_wave (hh : 0 < h) (ξ x : Plane) :
    wave (-(scaled h ξ)) h x = conj (posPhase x ξ) := by
  simp only [wave,modulation,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,innerSL_apply_apply,scaled,inner_neg_left,real_inner_smul_left,
    real_inner_comm ξ x,smul_eq_mul,posPhase,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp <;> ring

theorem lap_wave (hh : 0 < h) (ht : Test φ) (p x : Plane) :
    -(h:ℂ)^2 * lap (wave (-p) h * φ) x = wave (-p) h x *
      ((‖p‖:ℂ)^2 * φ x + 2*Complex.I*h*((p 0:ℂ)*dx 0 φ x+(p 1:ℂ)*dx 1 φ x)
        - (h:ℂ)^2 * lap φ x) := by
  have hd : direction (-p) φ x = -(p 0:ℂ)*dx 0 φ x - (p 1:ℂ)*dx 1 φ x := by
    unfold direction dx
    conv => lhs; rw [expansion p]
    rw [map_neg,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
    ring
  have ht' : ∀ f : Function2, ContDiff ℝ ∞ f →
      lap f x = trace₂ (basisVec 0) (basisVec 1) f x := fun f hf => lap_dx hf x
  have hs : ContDiff ℝ ∞ (wave (-p) h) := (modulation (-p) h).contDiff.cexp
  erw [ht' _ (hs.mul ht.1),wave_lap (ξ := -p) (u := basisVec 0) (v := basisVec 1) hh
    (by simp only [basis_component]; exact expansion (-p))
    (by simp only [basis_component]; exact square_sum (-p)) ht.1,norm_neg,lower,
    Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hd,ht' _ ht.1]
  ring

def PDE (n : Plane → ℝ) (h E : ℝ) (f d e g : Function2) : Prop :=
  ∀ ξ : Plane, (‖scaled h ξ‖:ℂ)^2 * 𝓕 f ξ =
    (E:ℂ)*𝓕 (lift n*f) ξ + (h:ℂ)^2*𝓕 g ξ -
      2*Complex.I*h*((scaled h ξ 0:ℂ)*𝓕 d ξ + (scaled h ξ 1:ℂ)*𝓕 e ξ)

theorem pde (hn : MediumBound n C) (hk : 0 < k) (hh : 0 < h)
    (hu : Continuous u) (he : equation (1/k) n u 0) (ht : Test φ) :
    PDE n h ((h*k)^2) (φ*u) (dx 0 φ*u) (dx 1 φ*u) (lap φ*u) := by
  intro ξ
  let p := scaled h ξ
  let w := wave (-p) h
  let G := fun f : Function2 => fun x => conj (posPhase x ξ) * f x
  have hW : ContDiff ℝ ∞ w := (modulation (-p) h).contDiff.cexp
  obtain ⟨hi,hz⟩ := zero_forcing hk he _ (hW.mul ht.1) ht.2.mul_left
  have h₀ : Integrable (G (φ*u)) := direct_integrable (ht.cut hu).2.1 ξ
  have h₁ : Integrable (G (lift n*(φ*u))) :=
    direct_integrable ((ht.cut hu).product hn.continuous hn.bdd).2.1 ξ
  have h₂ : Integrable (G (lap φ*u)) := direct_integrable (ht.laplacian.cut hu).2.1 ξ
  have h₃ : Integrable (G (dx 0 φ*u)) := direct_integrable ((ht.diff 0).cut hu).2.1 ξ
  have h₄ : Integrable (G (dx 1 φ*u)) := direct_integrable ((ht.diff 1).cut hu).2.1 ξ
  have hi₁ := h₁.const_mul (((h*k)^2:ℝ):ℂ)
  have hi₂ := h₂.const_mul ((h:ℂ)^2)
  have hi₃ := ((h₃.const_mul (p 0:ℂ)).add (h₄.const_mul (p 1:ℂ))).const_mul
    (2*Complex.I*h)
  let H := fun x => (‖p‖:ℂ)^2*G (φ*u) x -
    ((((h*k)^2:ℝ):ℂ)*G (lift n*(φ*u)) x + (h:ℂ)^2*G (lap φ*u) x -
      2*Complex.I*h*((p 0:ℂ)*G (dx 0 φ*u) x + (p 1:ℂ)*G (dx 1 φ*u) x))
  have hiH : (∫ x, H x) = 0 := by
    refine Eq.trans (b := (h:ℂ)^2 * ∫ x, u x *
      (-lap (w*φ) x-(k:ℂ)^2*(n x:ℂ)*(w*φ) x) - (0:Function2) x * (w*φ) x)
        ?_ (by erw [hz,mul_zero])
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have hL := lap_wave hh ht p x
    change -(h:ℂ)^2 * lap (w * φ) x = w x * _ at hL
    have hx : conj (posPhase x ξ) = w x := (plane_wave hh ξ x).symm
    simp only [H,G,hx,Pi.mul_apply,Pi.zero_apply,lift]
    push_cast
    linear_combination -u x * hL
  unfold H at hiH
  erw [integral_sub (h₀.const_mul ((‖p‖:ℂ)^2)) ((hi₁.add hi₂).sub hi₃),
    integral_sub (hi₁.add hi₂) hi₃,integral_add hi₁ hi₂] at hiH
  simp only [Pi.add_apply,Pi.sub_apply,integral_const_mul] at hiH
  rw [integral_add (h₃.const_mul _) (h₄.const_mul _),integral_const_mul,integral_const_mul] at hiH
  simp only [← direct_cyclic,direct]
  exact sub_eq_zero.mp hiH

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
