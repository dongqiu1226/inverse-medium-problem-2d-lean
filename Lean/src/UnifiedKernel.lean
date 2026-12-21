import UnifiedData

/-! Class C. main.tex 139–165 and 2281–2285. Lift the two-angle pattern
of a physical forward map to a continuous kernel on the product of the
two circles. The input is an L² class, so evaluating it on an individual
line of constant incidence is never used to obtain a representative. -/
noncomputable section
namespace Helmholtz.Main.Angular
open MeasureTheory Function Filter Set
open scoped Real Topology ContDiff
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.HourD
open Helmholtz.Instability.P1HS
open Helmholtz.Simple.Diff.Regularization (differentiableMedia fixed_unique)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 2200000

abbrev Material := ↥differentiableMedia
abbrev Frequency := ↥(Ioi (0 : ℝ))
abbrev KernelFamily := Material → Frequency → Kernel Angle

def Reads (F : Forward) (K : KernelFamily) : Prop :=
  ∀ (m : Material) (k : Frequency), ∀ᵐ z ∂arcPair, F m.val k.val z = K m k (az z.1) (az z.2)

/-- Descend the observation angle first, then incidence. Reversing
the factors twice keeps the physical order of the kernel arguments. -/
theorem descend (p : ℝ × ℝ → ℂ) (hc : Continuous p)
    (hx : ∀ x y, p (x + 2*π,y) = p (x,y))
    (hy : ∀ x y, p (x,y + 2*π) = p (x,y)) :
    ∃ K : Kernel Angle, ∀ x y : ℝ, K (az x) (az y) = p (x,y) := by
  let f := (⟨p,hc⟩ : C(ℝ × ℝ,ℂ)).curry
  have hf : Periodic f (2*π) := by
    intro x
    exact ContinuousMap.ext fun y => hx x y
  have ht : Continuous hf.lift :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr f.continuous
  let t : C(Angle,C(ℝ,ℂ)) := ⟨hf.lift,ht⟩
  let g : C(ℝ × Angle,ℂ) :=
    ⟨fun z => t z.2 z.1,t.continuous_uncurry_of_continuous.comp continuous_swap⟩
  have hg : Periodic g.curry (2*π) := by
    intro y
    apply ContinuousMap.ext
    intro a
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
    exact hy x y
  have hu : Continuous hg.lift :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr g.curry.continuous
  let u : C(Angle,C(Angle,ℂ)) := ⟨hg.lift,hu⟩
  let v : C(Angle × Angle,ℂ) :=
    ⟨fun z => u z.2 z.1,u.continuous_uncurry_of_continuous.comp continuous_swap⟩
  exact ⟨v.curry,fun _ _ => rfl⟩

private theorem turn_direction (t : ℝ) : direction (t+2*π) = direction t := by
  rw [direction_eq,direction_eq]
  simp [Helmholtz.Optimality.AngularParity.Disk.axis,Real.cos_add_two_pi,Real.sin_add_two_pi]

private theorem turn_incident (k t : ℝ) : incident k (t+2*π) = incident k t := by
  funext x
  simp only [Helmholtz.Acoustic.incident,turn_direction]

/-- Physical existence and the fixed-medium continuity theorem give
a representative for every positive frequency simultaneously. -/
theorem angular_kernel {F : Forward} {Y : Radial.Profile} (c : ClassicalFacts Y)
    (h : ForwardProblem differentiableMedia F) : ∃ K : KernelFamily, Reads F K := by
  have one (m : Material) (k : Frequency) :
      ∃ A : Kernel Angle, ∀ᵐ z ∂arcPair, F m.val k.val z = A (az z.1) (az z.2) := by
    have step (s : ℝ) : ∃ (v : ℝ → Plane → ℂ) (p : ℝ × ℝ → ℂ), 0 < s →
        (∀ θ, solution m.val s θ (v θ)) ∧
        (∀ θ, expansion s (v θ) (fun t => p (t,θ))) ∧
        p =ᵐ[arcPair] (F m.val s : ℝ × ℝ → ℂ) := by
      by_cases hs : 0 < s
      · obtain ⟨v,hv,p,hp,he⟩ := h m.val m.property s hs
        exact ⟨v,p,fun _ => ⟨hv,hp,he⟩⟩
      exact ⟨0,0,fun hp => (hs hp).elim⟩
    choose v p hv using step
    have hm : ContDiff ℝ 1 m.val.n := m.property
    have hc := c.continuity m.val.n (original hm) (fun s t θ => p s (t,θ)) (by
      intro s hs θ
      obtain ⟨hu,hp,_⟩ := hv s hs
      refine ⟨_,solution_eq (hu θ),?_⟩
      rw [← incident_eq,add_sub_cancel_left]
      exact expansion_eq.mp (hp θ))
    have hk : 0 < k.val := k.property
    have cp : Continuous (p k.val) :=
      hc.comp_continuous (continuous_const.prodMk continuous_id)
        (fun z => ⟨hk,mem_univ z⟩)
    obtain ⟨hu,hp,he⟩ := hv k.val hk
    have left (x y : ℝ) : p k.val (x+2*π,y) = p k.val (x,y) := by
      have hl := coefficient_limit (hp y) (x+2*π)
      have hturn (w : Plane → ℂ) : Helmholtz.Acoustic.demodulated k.val w (x+2*π) =
          Helmholtz.Acoustic.demodulated k.val w x := by
        funext r
        simp only [Helmholtz.Acoustic.demodulated,turn_direction]
      rw [hturn] at hl
      exact tendsto_nhds_unique hl (coefficient_limit (hp y) x)
    have right (x y : ℝ) : p k.val (x,y+2*π) = p k.val (x,y) := by
      have hs : solution m.val k.val y (v k.val (y+2*π)) := by
        simpa only [solution,turn_incident] using hu (y+2*π)
      have hu' := fixed_unique c m.property hk hs (hu y)
      have hd := hp (y+2*π)
      rw [hu'] at hd
      exact congrFun (coefficient_unique hd (hp y)) x
    obtain ⟨A,hA⟩ := descend (p k.val) cp left right
    refine ⟨A,?_⟩
    filter_upwards [he] with z hz
    exact hz.symm.trans (hA z.1 z.2).symm
  choose K hK using one
  exact ⟨K,hK⟩

#print axioms descend
#print axioms angular_kernel
end Helmholtz.Main.Angular
end
