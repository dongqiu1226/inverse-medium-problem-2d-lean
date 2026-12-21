import WFC1Lift
import WFC1Steps
import WFC1Physical

/-! TeX 2431–2479. Fit the actual L² profiles into the ordered
comparison. No comparison is required on the wrong side of a source.
The response on its own patch is kept distinct from the extrapolated
initial condition of a strict jump. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1

variable {c : ℂ} {ε : ℝ} {i m : ℕ} {rev : Bool}

def launch (i : ℕ) (y : GlobalWave) (x : ℕ → GlobalWave) (j : ℕ) :=
  if j = i then y else x j

theorem launch_extend (hc : ‖c‖ = 1) (hε : 0 ≤ ε)
    (y : GlobalWave) (x : ℕ → GlobalWave)
    (h : ∀ j, j+1 < m → follows rev i j → follows rev i (j+1) →
      ‖launch i y x (j+1) - (carrier rev c (j+1)/carrier rev c j) • launch i y x j‖ ≤ ε) :
    ∃ w : ℕ → GlobalWave, w i = y ∧ Adjacent m (carrier rev c) w ε ∧
      ∀ j, follows rev i j → i ≠ j → w j = x j := by
  let f := carrier rev c
  have hn (j) : f j ≠ 0 := norm_ne_zero_iff.mp (by
    change ‖carrier rev c j‖ ≠ 0
    rw [carrier_unit hc];exact one_ne_zero)
  let w := fun j => if follows rev i j then launch i y x j else (f j / f i) • y
  have hwi : w i = y := by simp [w,launch,follows]
  refine ⟨w,hwi,?_,fun j hj hj' => by simp only [w,if_pos hj,launch,if_neg (Ne.symm hj')]⟩
  intro j hj
  by_cases ht : follows rev i j ∧ follows rev i (j+1)
  · simpa only [w,if_pos ht.1,if_pos ht.2] using h j hj ht.1 ht.2
  have aux (l : ℕ) (hl : ¬follows rev i l ∨ l = i) : w l = (f l / f i) • y := by
    rcases hl with h'|h'
    · exact if_neg h'
    · subst l
      rw [hwi,div_self (hn i),one_smul]
  have h₁ : ¬follows rev i j ∨ j = i := by cases rev <;> simp [follows] at ht ⊢ <;> omega
  have h₂ : ¬follows rev i (j+1) ∨ j+1 = i := by cases rev <;> simp [follows] at ht ⊢ <;> omega
  have he : f (j+1)/f j * (f j / f i) = f (j+1)/f i := by field_simp [hn j,hn i]
  change ‖w (j+1) - (f (j+1)/f j) • w j‖ ≤ ε
  rw [aux _ h₁,aux _ h₂,smul_smul,he,sub_self,norm_zero]
  exact hε

def incoming (r : ℕ) (L : ℝ) (P : ℕ → LocalOp) (u : Waves area) (j : ℕ) :=
  sgn r j • localSource L j (P j u)

theorem incoming_eq {r j : ℕ} (L : ℝ) (P : ℕ → LocalOp) (u : Waves area) (hj : j < 2^r) :
    P j u = sgn r j • liftPatch L j (incoming r L P u j) := by
  rw [incoming,map_zsmul,source_recover]
  rcases sign_unit r j hj with h|h <;> simp [h]

set_option maxHeartbeats 1200000 in
theorem directed_profiles {r n : ℕ} (L : ℝ) (P : ℕ → LocalOp) (G : LocalOp)
    (B : Waves area →L[ℂ] ℂ) (u : Waves area) (D J : GlobalWave → GlobalWave)
    (hc : ‖c‖ = 1) (hε : 0 ≤ ε)
    (hin : Adjacent (2^r) (carrier rev c) (incoming r L P u) ε)
    (hout : ∀ y, Orbit (incoming r L P u 0) D J n y →
      Adjacent (2^r) (carrier (!rev) c) (fun j => B (liftPatch L j y)) ε)
    (hdiag : ∀ m < n, ∀ y, Orbit (incoming r L P u 0) D J m y → ∀ i < 2^r,
      ‖P i (G (liftPatch L i y)) - sgn r i • liftPatch L i (D y)‖ ≤ ε)
    (hstep : ∀ m < n, ∀ y, Orbit (incoming r L P u 0) D J m y → ∀ i < 2^r,
      let x := launch i (J y) (incoming r L P (G (liftPatch L i y)))
      ∀ j, j+1 < 2^r → follows rev i j → follows rev i (j+1) →
        ‖x (j+1) - (carrier rev c (j+1)/carrier rev c j) • x j‖ ≤ ε) :
    Directed r n rev (G.restrictScalars ℝ) (fun i => (P i).restrictScalars ℝ)
      (B.restrictScalars ℝ) u (incoming r L P u 0) (fun i y => carrier rev c i • liftPatch L i y)
      D J (fun y => B (liftPatch L 0 y)) (((2^r:ℕ):ℝ)*ε) := by
  refine directed_steps hc hε (fun i _ => lift_contract L i) (fun i hi => incoming_eq L P u hi)
    hin hout hdiag ?_
  intro m hm y hy i hi
  obtain ⟨w,hw,hA,he⟩ := launch_extend hc hε (J y)
    (incoming r L P (G (liftPatch L i y))) (hstep m hm y hy i hi)
  refine ⟨w,hw,hA,?_⟩
  intro j hj ho hne
  rw [he j ho hne]
  exact incoming_eq L P _ hj

#print axioms launch_extend
#print axioms incoming_eq
#print axioms directed_profiles
end Helmholtz.Instability.P1HS.Cone.WFC1

