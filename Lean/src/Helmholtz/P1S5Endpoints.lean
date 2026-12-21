import Helmholtz.P1S5AngularJets
import Helmholtz.P1TravelPair

/-!
Class C. Lemma 5.9, source/main.tex 3082–3103 and 3197–3206.
At an endpoint in the vertical strip both individual phases gain the
extra power. Outside that strip only the difference needs this gain.
The estimates use no angular neighborhood of uniform width.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open Helmholtz.Concentration Helmholtz.P1ChordArea Real

set_option maxHeartbeats 1300000
local instance : Fact (0 < 2*π) := ⟨period_pos⟩

theorem vertical {z : Plane} {c : ℝ} (hc : c < 1/32)
    (hz : ‖z‖ = 1/3) (hx : |z 0| ≤ c) : 1/4 ≤ |z 1| := by
  have hh : (z 0)^2+(z 1)^2 = (1/3:ℝ)^2 := by
    rw [← hz,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  nlinarith only [hh,sq_abs (z 0),sq_abs (z 1),abs_nonneg (z 1),
    pow_le_pow_left₀ (abs_nonneg _) (hx.trans hc.le) 2]

theorem border {z : Pair} (hz : z ∈ valid) :
    ‖start z‖ = 1/3 ∧ ‖finish z‖ = 1/3 := by
  have hh := (halfChord_bounds hz).1
  unfold start finish
  constructor
  · nlinarith [endpoint_norm z (-halfChord z),norm_nonneg (endpoint z (-halfChord z))]
  nlinarith [endpoint_norm z (halfChord z),norm_nonneg (endpoint z (halfChord z))]

def Correction (J : ℕ) (h p B : ℝ) (f : ℝ → ℂ) :=
  ∃ a : ℕ → Wave, Stack a (J+1) ∧ Size a (J+2) h (p+1/2) B ∧
    f = asReal (project true (a 0))

theorem Correction.bound {J k : ℕ} {h p B : ℝ} {f : ℝ → ℂ}
    (hc : Correction J h p B f) (hh : 0 < h) (hk : k ≤ J+1) (θ : ℝ) :
    ‖iteratedDeriv k f θ‖ ≤ 2*B*h^(p-(k:ℝ)) := by
  obtain ⟨a,ha,hb,rfl⟩ := hc
  simpa only [add_sub_cancel_right] using projected_jet ha hb hh true hk θ

theorem Correction.sub_jet {J k : ℕ} {h p B : ℝ} {f g : ℝ → ℂ}
    (hf : Correction J h p B f) (hg : Correction J h p B g)
    (hk : k ≤ J+1) :
    iteratedDeriv k (fun θ => f θ-g θ) = iteratedDeriv k f - iteratedDeriv k g := by
  obtain ⟨a,ha,_,rfl⟩ := hf
  obtain ⟨b,hb,_,rfl⟩ := hg
  rw [projected_sub ha hb,(ha.sub hb).derivative true hk,ha.derivative true hk,
    hb.derivative true hk,(ha k hk).project_sub (hb k hk)]
  rfl

theorem vertical_gain {J k : ℕ} {h p B : ℝ} {f g : ℝ → ℂ}
    (hf : Correction J h p (B*h^((J:ℝ)+2)) f)
    (hg : Correction J h p (B*h^((J:ℝ)+2)) g)
    (hh : 0 < h) (hk : k ≤ J+1) (θ : ℝ) :
    ‖iteratedDeriv k f θ-iteratedDeriv k g θ‖ ≤
      4*B*h^(p-(k:ℝ))*h^((J:ℝ)+2) := by
  refine (norm_sub_le _ _).trans ((add_le_add (hf.bound hh hk θ)
    (hg.bound hh hk θ)).trans_eq ?_)
  ring

#print axioms vertical
#print axioms border
#print axioms Correction.bound
#print axioms Correction.sub_jet
#print axioms vertical_gain
end Helmholtz.P1S5Angular
end
