import FlowTube21
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp} {p : Transfer ν M a D f}
    {S : SphereChart (Waves ν)} {Q B : Family (Waves ν)}
set_option maxHeartbeats 2000000


def hamiltonField (g : PhasePt → ℝ) (x : PhasePt) : PhasePt :=
  let L := fderiv ℝ g x
  (-((L (0,1):ℂ) + (L (0,Complex.I):ℂ)*Complex.I),
    (L (1,0):ℂ) + (L (Complex.I,0):ℂ)*Complex.I)

theorem field_regular {g : PhasePt → ℝ} {x : PhasePt} (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ 1 (hamiltonField g) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by change ((2:ℕ) : ℕ∞ω) ≤ ∞; rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  have he (v : PhasePt) : ContDiffAt ℝ 1 (fun z => (fderiv ℝ g z v : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hd.clm_apply contDiffAt_const)
  exact ((he (0,1)).add ((he (0,Complex.I)).mul contDiffAt_const)).neg.prodMk
    ((he (1,0)).add ((he (Complex.I,0)).mul contDiffAt_const))

theorem scalar_line {g : PhasePt → ℝ} {x : PhasePt} (hg : ContDiffAt ℝ ∞ g x)
    (v : PhasePt) : HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hv : HasFDerivAt g (fderiv ℝ g x) (x+(0:ℝ) • v) := by
    simpa using (hg.differentiableAt (by simp)).hasFDerivAt
  exact hv.comp_hasDerivAt 0 hl

theorem reassemble (z : ℂ) :
    (inner ℝ (1:ℂ) z:ℂ) + (inner ℝ Complex.I z:ℂ)*Complex.I = z := by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  apply Complex.ext <;> simp

theorem solve_ray {g : PhasePt → ℝ} {U : Set PhasePt} {T : ℝ} {x : PhasePt}
    {Y : ℝ → PhasePt} (hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g z) (h : Backwards g T U x Y)
    (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt Y (hamiltonField g (Y s)) s := by
  obtain ⟨u,w,hu,hw,e⟩ := h.2.2.2.2 s hs
  have hd := hg _ (h.2.2.1 (Ioo_subset_Icc_self hs))
  have left (v : ℂ) : fderiv ℝ g (Y s) (0,v) = -inner ℝ v u := by
    apply HasDerivAt.unique _ (e v).1
    simpa only [Prod.smul_mk,smul_zero,show ∀ z : ℂ, Y s + (0,z) = ((Y s).1,(Y s).2+z) from fun z => by ext <;> simp,show ∀ z : ℂ, Y s + (z,0) = ((Y s).1+z,(Y s).2) from fun z => by ext <;> simp] using
      scalar_line hd (0,v)
  have right (v : ℂ) : fderiv ℝ g (Y s) (v,0) = inner ℝ v w := by
    apply HasDerivAt.unique _ (e v).2
    simpa only [Prod.smul_mk,smul_zero,show ∀ z : ℂ, Y s + (0,z) = ((Y s).1,(Y s).2+z) from fun z => by ext <;> simp,show ∀ z : ℂ, Y s + (z,0) = ((Y s).1+z,(Y s).2) from fun z => by ext <;> simp] using
      scalar_line hd (v,0)
  have eq : hamiltonField g (Y s) = (u,w) := by
    simp only [hamiltonField,left,right,Complex.ofReal_neg,neg_mul,← neg_add,neg_neg,reassemble]
  rw [eq]
  exact hu.prodMk hw

#print axioms solve_ray
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end

