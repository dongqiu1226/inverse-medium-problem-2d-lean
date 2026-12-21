import WFC1Profiles
import WFC1Modes
import WFC3Lens

/-! Section 6.2. Fix both comparison profiles from actual one-bounce
experiments. Returning to a patch uses the zeroth diagonal. Moving to
a new patch uses the nearest downstream trace divided by the physical
half-turn phase. These definitions do not depend on a visit word. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip

def clock (r : ℕ) (k : ℝ) := P1Strip.phase (P1Strip.angular (k / frequency r))

theorem clock_unit (r : ℕ) (k : ℝ) : ‖clock r k‖ = 1 := P1Strip.phase_norm _

theorem clock_spherical (r : ℕ) (k : ℝ) :
    clock r k = P1Sphere.factor (Sphere.parameter (frequency r) k) :=
  (P1Strip.WFC1.strip_phase k _).trans (P1Strip.WFC1.spectral_phase_eq k _).symm

variable (r : ℕ) (k : ℝ) (P : ℕ → LocalOp) (G : LocalOp)
    (B : Waves area →L[ℂ] ℂ) (u : Waves area) (n : ℕ) (rev : Bool) (ε : ℝ)

def traceAt (i : ℕ) (y : GlobalWave) :=
  incoming r (spacing r) P (G (liftPatch (spacing r) i y))

def repeatVisit (y : GlobalWave) := traceAt r P G 0 y 0

def newVisit (y : GlobalWave) := (clock r k)⁻¹ •
  (if rev then traceAt r P G 1 y 0 else traceAt r P G 0 y 1)

def reachable := Orbit (incoming r (spacing r) P u 0) (repeatVisit r P G)
  (newVisit r k P G rev)

/-- Local analytic obligations. The detector is tested only at the final
reachable sources. The upstream tail is tested on earlier sources. -/
structure LocalEstimates : Prop where
  incidence : Adjacent (2^r) (carrier rev (clock r k)) (incoming r (spacing r) P u) ε
  detection : ∀ y, reachable r k P G u rev n y →
    Adjacent (2^r) (carrier (!rev) (clock r k)) (fun j => B (liftPatch (spacing r) j y)) ε
  diagonal : ∀ m < n, ∀ y, reachable r k P G u rev m y → ∀ i < 2^r,
    ‖P i (G (liftPatch (spacing r) i y)) - sgn r i • liftPatch (spacing r) i
      (repeatVisit r P G y)‖ ≤ ε
  downstream : ∀ m < n, ∀ y, reachable r k P G u rev m y → ∀ i < 2^r,
    let x := launch i (newVisit r k P G rev y) (traceAt r P G i y)
    ∀ j, j+1 < 2^r → follows rev i j → follows rev i (j+1) →
      ‖x (j+1) - (carrier rev (clock r k) (j+1)/carrier rev (clock r k) j) • x j‖ ≤ ε
  upstream : ∀ m < n, ∀ y, reachable r k P G u rev m y → ∀ i < 2^r, ∀ j < 2^r,
    ¬follows rev i j → ‖P j (G (liftPatch (spacing r) i y))‖ ≤ ε

set_option maxHeartbeats 1400000 in
theorem edge_steps (hε : 0 ≤ ε) (h : LocalEstimates r k P G B u n rev ε) :
    Steps r n rev (G.restrictScalars ℝ) (fun i => (P i).restrictScalars ℝ)
      (B.restrictScalars ℝ) u (incoming r (spacing r) P u 0)
      (fun i y => carrier rev (clock r k) i • liftPatch (spacing r) i y)
      (repeatVisit r P G) (newVisit r k P G rev)
      (fun y => B (liftPatch (spacing r) 0 y)) (((2^r:ℕ):ℝ)*ε) := by
  have hd := directed_profiles (r:=r) (n:=n) (rev:=rev) (spacing r) P G B u
    (repeatVisit r P G) (newVisit r k P G rev) (clock_unit r k) hε
    h.incidence h.detection h.diagonal h.downstream
  refine ⟨hd.incoming,hd.detector,?_⟩
  intro m hm y hy i hi j hj
  by_cases hij : follows rev i j
  · rw [if_pos hij]
    exact hd.transition m hm y hy i hi j hj hij
  · rw [if_neg hij,sub_zero]
    change ‖P j (G (carrier rev (clock r k) i • liftPatch (spacing r) i y))‖ ≤ _
    rw [map_smul,map_smul,norm_smul,carrier_unit (clock_unit r k),one_mul]
    exact (h.upstream m hm y hy i hi j hj hij).trans
      (le_mul_of_one_le_left hε (by exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n:=r))))

#print axioms clock_unit
#print axioms clock_spherical
#print axioms edge_steps
end Helmholtz.Instability.P1HS.Cone.WFC1
