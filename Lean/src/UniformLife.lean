import LengthVariation

/-!
Appendix A. Uniform upper bound on the existence time of a smooth
family of periodic curve-shortening trajectories in a fixed disk.
Classical existence, regularity up to the first singularity, embeddedness
and what happens at this singularity are distinct open obligations.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening

def SmoothOn (m : Plane → ℝ) (R T : ℝ) (P : ℝ → ℝ) (X p : Family) : Prop :=
  ContinuousOn P (Icc 0 T) ∧
    ∀ t ∈ Ioo 0 T, ∃ F V U, Motion m R P X p t F V U

def GapOn (D : Set (Plane → ℝ)) (R d : ℝ) : Prop :=
  ∀ m ∈ D, ∀ (P : ℝ) (X p F : ℝ → Plane),
    Loop m R P X p F → d ≤ ∫ t in (0:ℝ)..P, ‖F t‖

theorem length_decay {D : Set (Plane → ℝ)} {m : Plane → ℝ} {R C T d : ℝ}
    {P : ℝ → ℝ} {X p : Family} (hm : Coefficient m C) (h : m ∈ D)
    (hg : GapOn D R d) (hd : 0 < d) (hT : 0 ≤ T) (hs : SmoothOn m R T P X p) :
    2*C*(P T)^2 + d^2*T ≤ 2*C*(P 0)^2 := by
  let A := fun t => 2*C*(P t)^2 + d^2*t
  have hA : ContinuousOn A (Icc 0 T) :=
    (continuousOn_const.mul (hs.1.pow 2)).add (continuousOn_const.mul continuousOn_id)
  have ha (t : ℝ) (ht : t ∈ interior (Icc 0 T)) :
      HasDerivAt A (4*C*P t*deriv P t + d^2) t := by
    rw [interior_Icc] at ht
    obtain ⟨F,V,U,h₀⟩ := hs.2 t ht
    convert! ((h₀.dpTime.hasDerivAt.pow 2).const_mul (2*C)).add
      ((hasDerivAt_id' t).const_mul (d^2)) using 1 <;> simp [A] <;> ring
  have hanti : AntitoneOn A (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hA
    · exact fun t ht => (ha t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(ha t ht).deriv]
      rw [interior_Icc] at ht
      obtain ⟨F,V,U,h₀⟩ := hs.2 t ht
      linarith [h₀.dissipation hm hd (hg m h _ _ _ _ h₀.loop)]
  simpa only [A,mul_zero,add_zero] using
    hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT

/-- Quantifiers place the time before the metric, curve, length
and all regular times T. Only the initial half-length bound is used. -/
theorem uniform_life {D : Set (Plane → ℝ)} {R C L : ℝ} (hc : compactC1 D)
    (hm : ∀ m ∈ D, Coefficient m C) (hf : ∀ m ∈ D, flatOutside m R)
    (he : ∀ m ∈ D, leaves m R) (hC : 0 < C) (hL : 0 < L) :
    ∃ A : ℝ, 0 < A ∧ ∀ m ∈ D, ∀ (T : ℝ) (P : ℝ → ℝ) (X p : Family),
      0 ≤ T → 0 ≤ P 0 → P 0 ≤ L → SmoothOn m R T P X p → T ≤ A := by
  obtain ⟨d,hd,hg⟩ := force_gap hc hm hf he hC
  refine ⟨2*C*L^2/d^2,by positivity,?_⟩
  intro m h T P X p ht h₀ h₁ hs
  have hu := length_decay (hm m h) h hg hd ht hs
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2)
    (by positivity : 0 ≤ 2*C)
  rw [le_div_iff₀ (by positivity)]
  linarith [show 0 ≤ 2*C*(P T)^2 by positivity]

#print axioms length_decay
#print axioms uniform_life

end Helmholtz.Concentration.Shortening
end
