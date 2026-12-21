import WFC3Physical
import WFC3Mass
import WFC0Samples

/-! TeX 2242–2249 and 2600–2614. Apply the real-frequency L² lower
bound to the actual signed patches, with the same pair for each cell
of the ceiling partition. The finite prefix is admissible as well. -/
noncomputable section
open Filter MeasureTheory Helmholtz.Data Helmholtz.Critical.WFC0
open Helmholtz.Instability.P1Flow
namespace Helmholtz.Instability.Strip

def Geometric (m : Medium) : Prop :=
  Model.SmallProfile m.n ∧ EmbeddedRays m ∧ Conjugate m

abbrev GeometricTwins := {x : Medium × Medium // Geometric x.1 ∧ Geometric x.2}

namespace LensData
variable {R P : ℕ} (h : LensData R P)

theorem norm_sq (N : ℝ) :
    ‖h.model.rippleL2 N‖ ^ 2 = ∫ z : Plane, (h.model.χ z * Real.cos (N*z 1))^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(h.model.ripple_lp N).coeFn_toLp] with z hz
  change h.model.rippleL2 N z = h.model.Q N z at hz
  rw [real_inner_self_eq_norm_sq,hz,Real.norm_eq_abs,sq_abs]
  rfl

theorem mass_positive :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop, c ≤ ‖h.model.rippleL2 N‖ := by
  have hn : h.model.χ !₂[0,h.W/8] ≠ 0 := (copies_nonzero R h.W_pos).trans_ne one_ne_zero
  obtain ⟨c,hc,hm⟩ := mass_lower h.model.sc.continuous h.model.cc hn
  refine ⟨c,hc,?_⟩
  filter_upwards [hm] with N hN
  rw [← h.norm_sq N] at hN
  nlinarith [norm_nonneg (h.model.rippleL2 N)]

def mass (N : ℝ) := ‖h.model.rippleL2 N‖

def onPair (N a : ℝ) (x : GeometricTwins) : Prop :=
  x.val.1.n = h.model.sampleCoefficient N a ∧ x.val.2.n = h.model.sampleCoefficient N (-a)

theorem samples {r J : ℝ} (hr : 2 ≤ r) (hJ : 4*r^2 < J) :
    ∃ c : ℝ, 0 < c ∧ ∃ pair : ℕ → GeometricTwins,
      ∀ᶠ K : ℝ in atTop,
        let H := (⌈K⌉₊ : ℝ)
        let N := scaleAt J H
        let a := amplitude h.mass r J H
        let x := pair ⌈K⌉₊
        c ≤ h.mass N ∧ h.onPair N a x ∧
        energyError x.val.1 x.val.2 = 2*a*h.mass N ∧
        energyError x.val.1 x.val.2 = H^(-(1/r)) := by
  obtain ⟨c,hc,hm⟩ := h.mass_positive
  obtain ⟨A,_,ht⟩ := h.twins
  refine ⟨c,hc,signed_samples h.onPair (fun x => energyError x.val.1 x.val.2)
    (Q:=h.mass) hc hm hr hJ ?_⟩
  filter_upwards [eventually_ge_atTop A] with N hN
  intro a ha ha'
  obtain ⟨p,m,hp,hm',sp,sm,rp,rm,cp,cm,g⟩ :=
    ht N hN a (by rw [abs_of_pos ha];exact ha')
  exact ⟨⟨(p,m),⟨sp,rp,cp⟩,⟨sm,rm,cm⟩⟩,⟨hp,hm'⟩,g⟩

#print axioms norm_sq
#print axioms mass_positive
#print axioms samples
end LensData
end Helmholtz.Instability.Strip
end
