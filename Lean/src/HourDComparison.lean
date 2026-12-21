import HourDRowInput
import ScPhysicalComparison
import ScProjectedLow

/-!
§4.7, C¹,¹ branch. The physical change is smooth minus original. Keep
both linear terms in precisely the order of the measured interaction
and retain the double change, including its sign.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.HourD (Operators PhysicalCuts BoundedCuts RowGains BandGains)
open Helmholtz.Nontrapping.EscapeGraph

def DefectCuts (n m q : Medium) (h C : ℝ) : Prop :=
  ∃ Q Q₀ : Op, spatial (fun x => m x - n x) Q ∧ spatial q Q₀ ∧
    ‖Q‖ ≤ C*(radius h)^2 ∧ ‖Q₀‖ ≤ C*h^(31/16:ℝ) ∧ ‖Q-Q₀‖ ≤ C*h^2

/-- On the actual support of both sources the outgoing cut may
be narrowed by a norm-one plateau. This avoids asserting continuity
of a Green kernel multiplied by the characteristic of an open disk. -/
def GreenWindowOn (L : ℝ) (R : ℝ → Resolvent) (m q : Medium) (K : Kernel) (a b h C : ℝ) : Prop :=
  ∀ E ∈ Icc (a^2) (b^2), ∃ (p : Weights m) (W : Op),
    (∃ R' : Resolvent, ‖R'‖ ≤ ‖R (Real.sqrt E/h)‖ ∧
      cutResolvent R' m (Real.sqrt E/h) (3/2) L ∧
      ‖outgoing (Real.sqrt E/h) R' - energyJ p E W‖ ≤ C) ∧
    kernelAction W (K E) ∧ Continuous (Function.uncurry (lowKernel E m q (K E))) ∧
    ∃ B : ℝ, ∀ x y, ‖lowKernel E m q (K E) x y‖ ≤ B

abbrev GreenWindow := GreenWindowOn 2

def handCost (C : ℝ) := 2*smoothCost C + (2*π)⁻¹*C*C

variable {G : Set Medium} {D : Operators} {a b L h S k k₀ A B C Q M P d T : ℝ}
  {n m n' m' q q' : Medium} {K K' : Kernel} {e : ℕ → CircleL2}
  {f z : Signal} {s t r w : RowFamily} {χ : ℝ → ℝ}

theorem two_changes (he : circleBasis e) (hh : 0 < h) (hu : h ≤ 1) (hc : 0 ≤ C)
    (hr : RowGains h L C r s) (hw : RowGains h L C w t) (hv : onDisk L f) (hf : ‖f‖ ≤ S)
    {X Y : TwoAngles}
    (h₁ : ‖orderedInteraction false (diskRow L s - diskRow L r) (diskRow L t) f - X‖ ≤
      smoothCost C*h^(3/2:ℝ)*S)
    (h₂ : ‖orderedInteraction true (diskRow L t - diskRow L w) (diskRow L s) f - Y‖ ≤
      smoothCost C*h^(3/2:ℝ)*S) :
    ‖interaction s t f - X - Y - interaction r w f‖ ≤ handCost C*h^(3/2:ℝ)*S := by
  have hd := double_change he hh hu hc hc hr.original.1 hr.smooth.1 hr.deltaColumn hw.deltaRow f
  have hd' := hd.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  let U := orderedInteraction false (diskRow L s - diskRow L r) (diskRow L t) f
  let V := orderedInteraction true (diskRow L t - diskRow L w) (diskRow L s) f
  let Z := interaction (diskRow L s-diskRow L r) (diskRow L t-diskRow L w) f
  have ha : interaction s t f - interaction r w f = U + V - Z := by
    rw [disk_interaction hv s t,disk_interaction hv r w]
    exact interaction_double hr.smooth hr.original hw.smooth.1 hw.original.1 f
  rw [show interaction s t f - X - Y - interaction r w f =
    (U-X)+(V-Y)-Z from by rw [sub_eq_iff_eq_add.mp ha]; abel]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add h₁ h₂) hd').trans_eq (by unfold handCost; ring)

theorem energy_parameter (hh : 0 < h) {E : ℝ} (hE : 0 ≤ E) :
    energyOf h (Real.sqrt E/h) = E := by
  rw [energyOf,mul_div_cancel₀ _ hh.ne',Real.sq_sqrt hE]

theorem low_comparison (he : circleBasis e) (rev : Bool)
    (hp : PhysicalCuts D G T) (hb : BoundedCuts D G T k₀ A)
    (hel : ∀ n ∈ G, Eligible d n) (hn : n ∈ G) (hm : m ∈ G)
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hu : h ≤ 1)
    (hk₀ : k₀ ≤ a/h) (hL : 3/2 ≤ L) (hT : L < T)
    (hc : 0 ≤ C) (hC : A*b ≤ C) (hS : 0 ≤ S)
    (hg : BandGains D n m a b h L C) (hd : DefectCuts n m q h C)
    (hw : GreenWindowOn L (D.R m) m q K a b h C)
    (hf : ‖f-z‖ ≤ C*h^(1/4:ℝ)*S) (hz : ‖z‖ ≤ C*S)
    {E : ℝ} (hE : E ∈ Icc (a^2) (b^2))
    (ht : rowControl (diskRow L t) C) :
    let k := Real.sqrt E/h
    ‖orderedInteraction rev (diskRow L (D.r m k)-diskRow L (D.r n k)) (diskRow L t) f -
      orderedInteraction rev (lowRow L E m q (K E) (D.r m k)) (diskRow L t) z‖ ≤
      smoothCost C*h^(3/2:ℝ)*S := by
  let k := Real.sqrt E/h
  have hband := wave_range ha hh hab hE
  have hk : 0 < k := (div_pos ha hh).trans_le hband.1
  have hl : k₀ ≤ k := hk₀.trans hband.1
  obtain ⟨p,W,⟨R',hR,hcut,hgap⟩,hW,hcont,B,hbound⟩ := hw E hE
  have hout : ‖outgoing k R'‖ ≤ C*h^(-1:ℝ) := by
    apply (outgoing_norm hk (hR.trans (hb.resolvent m hm k hl)) hb.nonneg).trans
    calc
      A*k ≤ A*(b/h) := mul_le_mul_of_nonneg_left hband.2 hb.nonneg
      _ = A*b*h^(-1:ℝ) := by rw [Real.rpow_neg_one,div_eq_mul_inv,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)
  obtain ⟨Q,Q₀,hQ,hQ₀,hq,hq₀,hhigh⟩ := hd
  have hgain := hg k hband
  have hpar : energyOf h k = E := energy_parameter hh ((sq_nonneg _).trans hE.1)
  have hgap' : ‖outgoing k R'-energyJ p (energyOf h k) W‖ ≤ C := by
    rw [hpar]
    exact hgap
  have hsame (x : Plane) (hx : 3/2 < ‖x‖) : m x = n x :=
    ((hel m hm).2.2 x hx).trans ((hel n hn).2.2 x hx).symm
  have h := physical_comparison (K := K E) (D := B) he rev hh hu hk hc hS hL hcut
    (hp.total n hn k hk) (hp.total m hm k hk) hsame
    (fun x _ => hp.angular n hn k hk x) (fun x _ => hp.angular m hm k hk x)
    hgain.original.1 hgain.smooth ht hgain.newColumn hgain.deltaColumn hout
    p hgap' hQ hQ₀ hq hq₀ hhigh hW (by rw [hpar]; exact hcont)
    (by rw [hpar]; exact hbound) hf hz
  rw [hpar] at h
  exact h

#print axioms two_changes
#print axioms low_comparison
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
