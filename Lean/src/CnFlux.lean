import CnAbsorb

/-!
Appendix A, lines 2768–2784. Use the constant-speed material coordinate. The tangential advection and change of the spatial density contribute one exact periodic derivative. Here m=2n and z=(Vκ)^(-n).
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

def invCurv (V : ℝ) (k : Scalar) : Scalar := fun t u ↦ (V*k t u)⁻¹
def zeta (V : ℝ) (k : Scalar) (n : ℕ) : Scalar := fun t u ↦ (invCurv V k t u)^n
def dz (n : ℕ) (z k p : ℝ) := -(n:ℝ)*z*p/k
def timePart (w wp z zt : ℝ) := wp*z^2+w*(2*z*zt)
def flux (n : ℕ) (w z a k ku : ℝ) := (a-2*(n:ℝ)/w*(ku/k))*z^2
def fluxU (n : ℕ) (w z a k ku au kuu : ℝ) :=
  (au-2*(n:ℝ)/w*((kuu*k-ku*ku)/k^2))*z^2 +
    (a-2*(n:ℝ)/w*(ku/k))*(2*z*dz n z k ku)

theorem flux_identity (n : ℕ) {w k wp kt : ℝ} (hw : 0 < w) (hk : 0 < k)
    (z a ku au kuu K : ℝ) (hp : wp=au-w*k^2)
    (ht : kt=(1/w^2)*kuu+(a/w)*ku+(K+k^2)*k) :
    timePart w wp z (dz n z k kt) + 2*((dz n z k ku)^2/w) =
      fluxU n w z a k ku au kuu + (-(2*(n:ℝ))*w*K*z^2) -
      ((2*(n:ℝ)+1)*w*k^2*z^2 +
        (2*(n:ℝ)*((n:ℝ)+1)*z^2*ku^2)/(w*k^2)) := by
  rw [hp,ht,timePart,fluxU]
  unfold dz
  field_simp
  <;> ring

theorem power_derivative {g : ℝ → ℝ} {V p x : ℝ}
    (hv : 0 < V) (hg : 0 < g x) (h : HasDerivAt g p x) (n : ℕ) :
    HasDerivAt (fun y ↦ ((V*g y)⁻¹)^n) (dz n (((V*g x)⁻¹)^n) (g x) p) x := by
  have hi := (h.const_mul V).inv (mul_ne_zero hv.ne' hg.ne')
  cases n with
  | zero => simpa [dz] using (hasDerivAt_const x (1:ℝ))
  | succ n =>
    have hu := hi.pow (n+1)
    convert hu using 1 <;> try rfl
    all_goals
      simp only [dz,Pi.inv_apply,Nat.add_sub_cancel,pow_succ,Nat.cast_add,Nat.cast_one]
      field_simp
      <;> ring

variable {w : ℝ → ℝ} {V t u : ℝ} {a k K : Scalar} {g : Chart}

theorem zeta_space (hv : 0 < V) (hk : 0 < k t u) (hd : C1At k t u) (n : ℕ) :
    HasDerivAt (zeta V k n t)
      (dz n (zeta V k n t u) (k t u) (U k t u)) u :=
  power_derivative hv hk hd.second n

theorem zeta_time (hv : 0 < V) (hk : 0 < k t u) (hd : C1At k t u) (n : ℕ) :
    HasDerivAt (fun s ↦ zeta V k n s u)
      (dz n (zeta V k n t u) (k t u) (T k t u)) t :=
  power_derivative (g := fun s => k s u) (x := t) hv hk hd.first n

def panelT (V : ℝ) (w : ℝ → ℝ) (k : Scalar) (n : ℕ) : Scalar :=
  fun t u ↦ timePart (w t) (deriv w t) (zeta V k n t u)
    (dz n (zeta V k n t u) (k t u) (T k t u))

theorem panel_derivative (hv : 0 < V) (hk : 0 < k t u) (hd : C1At k t u)
    (hw : DifferentiableAt ℝ w t) (n : ℕ) :
    HasDerivAt (fun s ↦ panel w (invCurv V k) n s u) (panelT V w k n t u) t := by
  have he := zeta_time hv hk hd n
  simpa [panel,zeta,panelT,timePart] using!
    hw.hasDerivAt.mul (he.pow 2)

def stream (V : ℝ) (w : ℝ → ℝ) (a k : Scalar) (n : ℕ) : Scalar :=
  fun t u ↦ flux n (w t) (zeta V k n t u) (a t u) (k t u) (U k t u)
def streamU (V : ℝ) (w : ℝ → ℝ) (a k : Scalar) (n : ℕ) : Scalar :=
  fun t u ↦ fluxU n (w t) (zeta V k n t u) (a t u) (k t u) (U k t u)
    (U a t u) (U (U k) t u)

theorem stream_derivative (hv : 0 < V) (hk : 0 < k t u)
    (h : Arc g w a k t u) (n : ℕ) :
    HasDerivAt (stream V w a k n t) (streamU V w a k n t u) u := by
  have hk' : HasDerivAt (U k t) (U (U k) t u) u := h.second.hasDerivAt
  have hq := (hk'.div h.here.dk.second hk.ne').const_mul (2*(n:ℝ)/w t)
  have hz := (zeta_space hv hk h.here.dk n).pow 2
  simpa [stream,streamU,flux,fluxU] using! (h.here.da.second.sub hq).mul hz

theorem flux_upper (hv : 0 < V) (hk : 0 < k t u) (h : Arc g w a k t u)
    (he : g.gaussian t u = K t u) (n : ℕ) :
    panelT V w k n t u + 2*((U (zeta V k n) t u)^2/w t) ≤
      streamU V w a k n t u + potential (w t) (K t) (zeta V k n t) n u := by
  have hw := h.here.wp
  have h₁ := h.evolution
  rw [he] at h₁
  have h₂ : U (zeta V k n) t u =
      dz n (zeta V k n t u) (k t u) (U k t u) :=
    (zeta_space hv hk h.here.dk n).deriv
  rw [h₂,panelT,streamU,potential,flux_identity n hw hk _ _ _ _ _
    (K t u) h.here.angular_velocity.1 h₁]
  exact sub_le_self _ (by positivity)

#print axioms flux_identity
#print axioms power_derivative
#print axioms zeta_space
#print axioms zeta_time
#print axioms panel_derivative
#print axioms stream_derivative
#print axioms flux_upper

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
