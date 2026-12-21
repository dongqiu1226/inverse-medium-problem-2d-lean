import HourFOrbit

/-! Pulling back a compact test by a reflected translation preserves the
free kinetic expression. The cutoff commutator is written in divergence
form, so it can be paired against first weak derivatives only. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open InnerProductSpace Laplacian
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

def diff (e : ℂ) (f : ℂ → ℂ) (x : ℂ) := fderiv ℝ f x e

variable {f g : ℂ → ℂ} {φ : C(ℂ,ℝ)}

theorem diff_smooth (e : ℂ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (diff e f) :=
  (hf.fderiv_right (m:=∞) le_rfl).clm_apply contDiff_const

theorem diff_twice (hf : ContDiff ℝ ∞ f) (x : ℂ) (v : Fin 2 → ℂ) :
    iteratedFDeriv ℝ 2 f x v = diff (v 0) (diff (v 1) f) x := by
  have hh : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    hf.differentiable_iteratedFDeriv (by simp) x
  rw [hh.iteratedFDeriv_succ_apply_left']
  have he : (fun z => iteratedFDeriv ℝ 1 f z (Fin.tail v)) = diff (v 1) f := by
    funext z
    rw [iteratedFDeriv_one_apply]
    rfl
  rw [he]
  rfl

theorem lap_sides (hf : ContDiff ℝ ∞ f) (x : ℂ) :
    Δ f x = diff 1 (diff 1 f) x + diff Complex.I (diff Complex.I f) x := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [diff_twice hf,diff_twice hf]
  rfl

theorem diff_mul (e : ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    diff e (f*g) = diff e f * g + f * diff e g := by
  funext z
  have ha := (hf.differentiable (by simp) z).hasFDerivAt
  have hb := (hg.differentiable (by simp) z).hasFDerivAt
  unfold diff
  rw [(ha.mul hb).fderiv]
  simp [mul_comm,add_comm]

theorem diff_add (e : ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    diff e (f+g) = diff e f + diff e g := by
  funext z
  have ha := (hf.differentiable (by simp) z).hasFDerivAt
  have hb := (hg.differentiable (by simp) z).hasFDerivAt
  unfold diff
  rw [(ha.add hb).fderiv]
  rfl

theorem twice_product (e : ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℂ) :
    diff e (diff e (f*g)) x =
      2*diff e (diff e f*g) x - diff e (diff e f) x * g x + f x * diff e (diff e g) x := by
  rw [diff_mul e hf hg,diff_add e (f:=diff e f*g) (g:=f*diff e g)
      ((diff_smooth e hf).mul hg) (hf.mul (diff_smooth e hg)),
    diff_mul e (diff_smooth e hf) hg,diff_mul e hf (diff_smooth e hg)]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

theorem kinetic_product (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (s : ℝ) (x : ℂ) :
    kinetic s (f*g) x = f x * kinetic s g x + (s^2:ℝ) •
      ((Δ f x)*g x - 2*(diff 1 (diff 1 f*g) x +
        diff Complex.I (diff Complex.I f*g) x)) := by
  rw [kinetic,kinetic,lap_sides (f:=f*g) (hf.mul hg),lap_sides hf,lap_sides hg,
    twice_product _ hf hg,twice_product _ hf hg]
  simp only [Complex.real_smul,Pi.mul_apply,Complex.ofReal_neg]
  ring

def flip (j b : ℕ) : ℂ →L[ℝ] ℂ :=
  if ((-1:ℝ)^j * (-1)^b) = 1 then .id ℝ ℂ else Complex.conjCLE.toContinuousLinearMap

theorem flip_sign (j b : ℕ) :
    ((-1:ℝ)^j * (-1)^b) = 1 ∨ ((-1:ℝ)^j * (-1)^b) = -1 :=
  sq_eq_one_iff.mp (sign_sq j b)

theorem affine_shift (r j b : ℕ) :
    shift r j b = fun z => flip j b z + (jump r j b : ℂ) := by
  funext z
  rcases flip_sign j b with e|e
  · apply Complex.ext <;> simp [shift_re,shift_im,flip,e]
  · have hn : (-1:ℝ) ≠ 1 := by norm_num
    apply Complex.ext <;> simp [shift_re,shift_im,flip,e,hn]

theorem shift_deriv (r j b : ℕ) (z : ℂ) : HasFDerivAt (shift r j b) (flip j b) z := by
  rw [affine_shift]
  exact (flip j b).hasFDerivAt.add_const _

theorem diff_shift (r j b : ℕ) (hf : ContDiff ℝ ∞ f) (e : ℂ) :
    diff e (f ∘ shift r j b) = diff (flip j b e) f ∘ shift r j b := by
  funext z
  have hd := (hf.differentiable (by simp) (shift r j b z)).hasFDerivAt
  rw [diff,(hd.comp z (shift_deriv r j b z)).fderiv]
  rfl

theorem diff_neg (e : ℂ) (f : ℂ → ℂ) : diff (-e) f = -diff e f := by
  funext z
  simp [diff]

theorem diff_negative (e : ℂ) (hf : ContDiff ℝ ∞ f) : diff e (-f) = -diff e f := by
  funext z
  unfold diff
  rw [(hf.differentiable (by simp) z).hasFDerivAt.neg.fderiv]
  rfl

theorem lap_shift (r j b : ℕ) (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    Δ (f ∘ shift r j b) z = Δ f (shift r j b z) := by
  rw [lap_sides (hf.comp (shift_smooth r j b)),lap_sides hf,
    diff_shift r j b hf,diff_shift r j b hf,
    diff_shift r j b (diff_smooth _ hf),diff_shift r j b (diff_smooth _ hf)]
  have he : flip j b 1 = 1 := by unfold flip; split <;> simp
  have hi : flip j b Complex.I = Complex.I ∨ flip j b Complex.I = -Complex.I := by
    unfold flip
    split <;> simp
  rw [he]
  rcases hi with e|e
  · rw [e]; rfl
  rw [e,diff_neg,diff_neg,diff_negative _ (diff_smooth _ hf),neg_neg]
  rfl

theorem kinetic_shift (r j b : ℕ) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    kinetic s (f ∘ shift r j b) = kinetic s f ∘ shift r j b := by
  funext z
  rw [kinetic,lap_shift _ _ _ hf]
  rfl

def cplx (φ : C(ℂ,ℝ)) := fun z => (φ z : ℂ)

theorem cplx_smooth (hs : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (cplx φ) :=
  Complex.ofRealCLM.contDiff.comp hs

theorem diff_cplx (hs : ContDiff ℝ ∞ φ) (e : ℂ) :
    diff e (cplx φ) = cplx (derivCut φ hs e) := by
  funext z
  have hd := (hs.differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ (Complex.ofRealCLM ∘ φ) z e = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp z hd).fderiv]
  rfl

theorem dcut_smooth (hs : ContDiff ℝ ∞ φ) (e : ℂ) : ContDiff ℝ ∞ (derivCut φ hs e) :=
  (hs.fderiv_right (m:=∞) le_rfl).clm_apply contDiff_const

def lapCut (φ : C(ℂ,ℝ)) (hs : ContDiff ℝ ∞ φ) :=
  derivCut (derivCut φ hs 1) (dcut_smooth hs 1) 1 +
    derivCut (derivCut φ hs Complex.I) (dcut_smooth hs Complex.I) Complex.I

theorem lap_cplx (hs : ContDiff ℝ ∞ φ) (x : ℂ) :
    Δ (cplx φ) x = cplx (lapCut φ hs) x := by
  rw [lap_sides (cplx_smooth hs),diff_cplx hs,diff_cplx hs,
    diff_cplx (dcut_smooth hs 1),diff_cplx (dcut_smooth hs Complex.I)]
  simp only [cplx,lapCut,ContinuousMap.add_apply,Complex.ofReal_add]

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
