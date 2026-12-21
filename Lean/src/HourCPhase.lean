import HourCRapid

/-!
The differentiated phase and the horizontal part of P are required
only on compact patch functions. No bounded derivative on L² and no
global smoothness of the off-axis input are needed.
-/
noncomputable section
namespace Helmholtz.Instability.RealWindow
open P1Off

variable {J : ℕ} {Y : Type} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Patch (D : Algebra J Y X) (E : Channel J Y X) where
  dy : Operators J Y X
  smooth : Point J Y → Submodule ℝ X
  dz : ∀ w a y, y ∈ smooth w →
    dy w (D.Z a w y) = D.Z a w (dy w y + ((a:ℝ)*w.μ) • y)
  dx : ∀ w a y, y ∈ smooth w →
    E.P w (D.Z a w y) - dy w (dy w (D.Z a w y)) =
      D.Z a w (E.P w y - dy w (dy w y))
  diff : ∀ w y, y ∈ smooth w → dy w y ∈ smooth w
  modulate : ∀ w a y, y ∈ smooth w → D.Z a w y ∈ smooth w
  outgoing : ∀ w y, y ∈ smooth w → E.G w (E.P w y) = y
  testing : ∀ w y, y ∈ smooth w → E.C w (E.P w y) = 0
  bounded : ∀ w a x, ‖D.Z a w x‖ ≤ ‖x‖

variable {D : Algebra J Y X} {E : Channel J Y X} (H : Patch D E)

theorem Patch.phase (w : Point J Y) (a : ℤ) (y : X) (hy : y ∈ H.smooth w) :
    E.P w (D.Z a w y) =
      D.Z a w (E.P w y + ((2*(a:ℝ))*w.μ) • H.dy w y + ((a:ℝ)^2*w.μ^2) • y) := by
  let b := (a:ℝ)*w.μ
  have hm : H.dy w y + b • y ∈ H.smooth w :=
    (H.smooth w).add_mem (H.diff w y hy) ((H.smooth w).smul_mem _ hy)
  have he := H.dx w a y hy
  rw [H.dz w a y hy,H.dz w a _ hm] at he
  rw [show (2*(a:ℝ))*w.μ = b+b by unfold b; ring,
    show (a:ℝ)^2*w.μ^2 = b*b by unfold b; ring,add_smul,mul_smul b b y]
  change E.P w (D.Z a w y) - D.Z a w (H.dy w (H.dy w y + b • y) +
    b • (H.dy w y + b • y)) = _ at he
  rw [sub_eq_iff_eq_add.mp he]
  simp only [map_sub,map_add,map_smul,smul_add]
  abel

theorem Patch.scaled_phase (w : Point J Y) (a : ℤ) (y : X) (hy : y ∈ H.smooth w) :
    E.P w (D.Z a w (w.μ⁻¹ • y)) =
      D.Z a w (w.μ⁻¹ • E.P w y + (2*(a:ℝ)) • H.dy w y + ((a:ℝ)^2*w.μ) • y) := by
  have hm := w.shift.1
  rw [H.phase w a _ ((H.smooth w).smul_mem _ hy),map_smul,map_smul,smul_smul,smul_smul,
    show 2*(a:ℝ)*w.μ*w.μ⁻¹ = 2*(a:ℝ) by field_simp,
    show (a:ℝ)^2*w.μ^2*w.μ⁻¹ = (a:ℝ)^2*w.μ by field_simp]

variable {S I : Type*} [AddCommGroup S] [Module ℝ S]
    {p : OffAxis.Jets S I} {c R : ℝ}

def dyError (hp : OffAxis.Chart p c R) (Q : Quantization J Y X S) (T : Step J Y S)
    (f : Point J Y → S) (v : Point J Y → X) (w : Point J Y) :=
  H.dy w (Q w (f w) (v w)) - Q w (etaOp hp (f w)) (v w) - w.k⁻¹ • Q w (T w (f w)) (v w)

def commError (E : Channel J Y X) (Q : Quantization J Y X S) (U : Step J Y S)
    (f : Point J Y → S) (v : Point J Y → X) (w : Point J Y) :=
  E.P w (Q w (f w) (v w)) - Q w (f w) (E.P w (v w)) - w.k⁻¹ • Q w (U w (f w)) (v w)

def combined (hp : OffAxis.Chart p c R) (T U : Step J Y S) (a : ℤ)
    (f : Point J Y → S) (w : Point J Y) :=
  (leading hp a w + remainder a T U w) (f w)

def oscillatory (D : Algebra J Y X) (Q : Quantization J Y X S)
    (a : ℤ) (f : Point J Y → S) : Operators J Y X :=
  shifted D a (fun w => Q w (f w))

def rescaled (f : Point J Y → S) (w : Point J Y) := w.μ⁻¹ • f w

set_option maxHeartbeats 900000 in
theorem Patch.ident (hp : OffAxis.Chart p c R) (Q : Quantization J Y X S)
    (T U : Step J Y S) (a : ℤ) (f : Point J Y → S) (v : Point J Y → X)
    (w : Point J Y) (hs : Q w (f w) (v w) ∈ H.smooth w) :
    let B := oscillatory D Q a (rescaled f)
    E.P w (B w (v w)) - B w (E.P w (v w)) -
      oscillatory D Q a (combined hp T U a f) w (v w) =
    D.Z a w ((2*(a:ℝ)) • dyError H hp Q T f v w +
      w.μ⁻¹ • commError E Q U f v w) := by
  dsimp only [oscillatory,shifted,LinearMap.comp_apply,rescaled]
  rw [map_smul,LinearMap.smul_apply,H.scaled_phase w a _ hs]
  change _ - D.Z a w ((w.μ⁻¹ • Q w (f w)) (E.P w (v w))) -
    D.Z a w (Q w ((2*(a:ℝ)) • etaOp hp (f w) + ((a:ℝ)^2*w.μ) • f w +
      (w.k⁻¹ • ((2*(a:ℝ)) • T w (f w)) + (w.k⁻¹/w.μ) • U w (f w))) (v w)) = _
  rw [← map_sub,← map_sub]
  congr 1
  simp only [dyError,commError,map_add,map_smul,LinearMap.smul_apply,
    LinearMap.add_apply,smul_sub,smul_smul,div_eq_mul_inv]
  rw [mul_comm w.k⁻¹ (2*(a:ℝ)),mul_comm w.k⁻¹ w.μ⁻¹]
  abel

#print axioms Patch.phase
#print axioms Patch.scaled_phase
#print axioms Patch.ident
end Helmholtz.Instability.RealWindow
end
