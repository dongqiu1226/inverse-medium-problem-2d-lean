import HourEProbe
import HourBResolvent

/-! Trace of a physical point source. The medium and free solutions
have the same singularity. In the first subtraction the source is the
free solution times 1-n, in the second it is the total solution times
n-1. No outgoing volume equation for Green functions is assumed. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Real
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.Data (Medium)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Direct.Comparison (InUnit freeKernel freeField)
open Helmholtz.Paper.SmoothRows (cutResolvent resolvent_representation remove_scale)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.WaveWindow.Control (homogeneous_difference)
set_option maxHeartbeats 2400000
local notation "Pt" => Helmholtz.Data.Plane

variable {n : Medium} {k M B : ℝ} {R : WholeMap} {H : Profile}
  {u w : Wave} {L : Wave → ℂ} {p : Bulk} {a : ℂ}

theorem extendedE_mul (hm : 0 ≤ M) (hn : MaterialBound M n.n)
    (hp : ∀ᵐ x ∂unitDisk, u x = a * p x) :
    ∀ᵐ x : Pt, (a • extended (multiply hm hn p)) x = errorSource 1 n.n u x := by
  obtain ⟨hd,_,ha,_⟩ := density_spec hm hn
  filter_upwards [Lp.coeFn_smul a (extended (multiply hm hn p)),
    extended_value (multiply hm hn p),on_disk hd,on_disk (ha p),on_disk hp]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,Pi.smul_apply,h₂,smul_eq_mul,errorSource,Pi.one_apply,Complex.ofReal_one]
  by_cases hx : x ∈ ballOne
  · rw [indicator_of_mem hx,h₄ hx,h₃ hx,h₅ hx,material]
    push_cast
    ring
  · rw [indicator_of_notMem hx,hn.2.2 x hx,Complex.ofReal_one]
    ring

theorem sourceE_disk (hm : 0 ≤ M) (hn : MaterialBound M n.n)
    (hk : 0 < k) (hR : cutResolvent R n.n k 7 7)
    (hu : equation (1/k) n.n u L) (hur : radiates (1/k) u)
    (hw : equation (1/k) 1 w L) (hwr : radiates (1/k) w)
    (hc : Continuous (u-w)) (hp : ∀ᵐ x ∂unitDisk, w x = a*p x) :
    ∀ᵐ x ∂unitDisk, u x = a*incidentSolve hm hn k (compress R) p x := by
  let g := multiply hm hn p
  have he : ∀ᵐ x : Pt, ((-a) • extended g) x = errorSource n.n 1 w x := by
    filter_upwards [extendedE_mul (n:=n) hm hn hp,Lp.coeFn_neg (a • extended g)] with x hx hneg
    change (a • extended g) x = _ at hx
    rw [neg_smul,hneg,Pi.neg_apply,hx,errorSource,errorSource]
    ring
  have hs := errorSource_supported (m:=n.n) (n:=1) (R:=7)
    (fun x hx => n.exterior x (by linarith)) (fun _ _ => rfl) w
  have ht := resolvent_representation hk hR (show Continuous (w-u) by
    simpa only [neg_sub] using hc.neg) hs he (equation_difference hu hw) (hwr.sub hur)
  rw [map_smul,smul_smul] at ht
  let b := (k:ℂ)^2 * (-a)
  have h₀ : ∀ᵐ x ∂unitDisk, ‖x‖ ≤ 7 → (b • R (extended g)) x = (w-u) x :=
    ae_restrict_of_ae ht
  have hb : ∀ᵐ x ∂unitDisk, (b • R (extended g)) x = b • R (extended g) x :=
    ae_restrict_of_ae (Lp.coeFn_smul b (R (extended g)))
  filter_upwards [hp,h₀,hb,unit_ae,compress_value R g,Lp.coeFn_add p ((k:ℂ)^2 • compress R g),
    Lp.coeFn_smul ((k:ℂ)^2) (compress R g)] with x hx h₁ h₂ h₃ h₄ h₅ h₆
  have h := h₁ (by linarith)
  rw [h₂,smul_eq_mul,Pi.sub_apply,hx] at h
  change u x = a * (p + (k:ℂ)^2 • compress R g) x
  rw [h₅,Pi.add_apply,h₆,Pi.smul_apply,smul_eq_mul,h₄]
  unfold b at h
  linear_combination h

theorem sourceE_free (c : ClassicalFacts H) (hm : 0 ≤ M) (hn : MaterialBound M n.n)
    (hk : 0 < k)
    (hu : equation (1/k) n.n u L) (hur : radiates (1/k) u)
    (hw : equation (1/k) 1 w L) (hwr : radiates (1/k) w)
    (hc : Continuous (u-w)) (hp : ∀ᵐ x ∂unitDisk, u x = a*p x) :
    u-w = freeField H k (fun x => (k:ℂ)^2 * errorSource 1 n.n u x) := by
  let f := fun x => (k:ℂ)^2 * errorSource 1 n.n u x
  have hi : InUnit f := by
    intro x hx
    simp [f,errorSource,n.exterior x hx]
  have hmem : MemLp f 2 volume := by
    have h := (Lp.memLp (a • extended (multiply hm hn p))).ae_eq
      (extendedE_mul (n:=n) hm hn hp)
    exact h.const_mul ((k:ℂ)^2)
  obtain ⟨hf,he,hr⟩ := c.green k hk f hmem hi.compact
  apply sub_eq_zero.mp
  exact c.unique 1 contDiff_const (fun _ => zero_lt_one) (fun _ _ => rfl) _ hk _
    (hc.sub hf)
    (homogeneous_difference (remove_scale hk (equation_difference hw hu)) he
      (ae_of_all _ fun _ => rfl)) ((hur.sub hwr).sub hr)

theorem sourceE_trace (c : ClassicalFacts H) (hm : 0 ≤ M) (hn : MaterialBound M n.n)
    (hk : 0 < k) (hR : cutResolvent R n.n k 7 7)
    (hu : equation (1/k) n.n u L) (hur : radiates (1/k) u)
    (hw : equation (1/k) 1 w L) (hwr : radiates (1/k) w)
    (hc : Continuous (u-w)) (hp : ∀ᵐ x ∂unitDisk, w x = a*p x)
    (B β : ℝ) :
    u (B • axis β) - w (B • axis β) = a * ((k:ℂ)^2 *
      ∫ z, pointKernel H k B β z * material n.n z * incidentSolve hm hn k (compress R) p z
        ∂unitDisk) := by
  have h := sourceE_disk hm hn hk hR hu hur hw hwr hc hp
  have he := sourceE_free c hm hn hk hu hur hw hwr hc h
  let x := B • axis β
  let f := fun z => freeKernel H k x z * ((k:ℂ)^2 * errorSource 1 n.n u z)
  have hi : InUnit f := by
    intro z hz
    simp [f,errorSource,n.exterior z hz]
  change (u-w) x = _
  rw [he]
  change (∫ z, f z) = _
  rw [hi.integral,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  simp only [f,freeKernel,x,norm_sub_rev z (B • axis β),pointKernel,gap,errorSource,
    Pi.one_apply,Complex.ofReal_one,hz,material,Complex.ofReal_sub]
  push_cast
  ring

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
