import CnFirstDisk

/-!
Appendix A, lines 2726–2736. The normal chosen by increasing angle
at the initial circle keeps its inward sign. The collar is not assumed
to supply a signed speed or an orientation.
-/
noncomputable section
open Set Filter
open scoped Topology Real
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

def left (p : Plane) := pair (-(p 1)) (p 0)
def normalTrace (φ : Levels) (Y : Family) (u t : ℝ) :=
  spatialPart φ t (Y t u) (left (deriv (Y t) u))

theorem left_pair (p v : Plane) : inner ℝ (left p) v = wedge p v := by
  rw [pair_formula]
  simp [left,pair,basis,wedge]
  <;> ring

theorem left_perp (v : Plane) : inner ℝ v (left v) = 0 := by
  rw [real_inner_comm,left_pair,wedge]
  ring

theorem left_norm (v : Plane) : ‖left v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,pair_formula,pair_formula]
  simp [left,pair,basis]
  <;> ring

theorem left_cont : Continuous left := by unfold left pair; fun_prop

variable {I : Set ℝ} {Y : Family} {φ : Levels} {t u : ℝ} {x : Plane}

theorem spatial_linear (φ : Levels) (t : ℝ) (x v w : Plane) (a b : ℝ) :
    spatialPart φ t x (a • v + b • w) =
      a*spatialPart φ t x v + b*spatialPart φ t x w := by
  have he : ((0:ℝ),a • v + b • w) = a • ((0:ℝ),v) + b • ((0:ℝ),w) := by
    ext <;> simp
  unfold spatialPart
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem Defining.annihilate (h : Defining I Y φ) (ht : t ∈ I)
    (hy : DifferentiableAt ℝ (Y t) u) :
    spatialPart φ t (Y t u) (deriv (Y t) u) = 0 := by
  have hc := ((h.regular t ht u).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u t).prodMk hy.hasDerivAt))
  have he : (fun s => φ t (Y t s)) = fun _ => (0:ℝ) :=
    funext (fun s => (h.trace t ht _).mpr ⟨s,rfl⟩)
  have hd : HasDerivAt (fun s => φ t (Y t s)) 0 u := by
    rw [he]
    exact hasDerivAt_const _ _
  exact hc.unique hd

theorem Defining.normal_formula (h : Defining I Y φ) (ht : t ∈ I)
    (hy : DifferentiableAt ℝ (Y t) u) (hv : 0 < ‖deriv (Y t) u‖) (w : Plane) :
    spatialPart φ t (Y t u) w =
      wedge (deriv (Y t) u) w / ‖deriv (Y t) u‖^2 * normalTrace φ Y u t := by
  let v := deriv (Y t) u
  have hl : 0 < ‖left v‖ := by rw [left_norm]; exact hv
  have he := normal_decomposition hv hl (left_perp v) w
  have hn : spatialPart φ t (Y t u) v = 0 := h.annihilate ht hy
  calc
    _ = spatialPart φ t (Y t u) ((inner ℝ v w/‖v‖^2) • v +
        (inner ℝ (left v) w/‖left v‖^2) • left v) := congrArg _ he
    _ = _ := by rw [spatial_linear,hn,mul_zero,zero_add,left_pair,left_norm] <;> rfl

theorem Defining.normal_nonzero (h : Defining I Y φ) (ht : t ∈ I)
    (hy : DifferentiableAt ℝ (Y t) u) (hv : 0 < ‖deriv (Y t) u‖) :
    normalTrace φ Y u t ≠ 0 := by
  intro he
  obtain ⟨w,hw⟩ := h.transverse t ht u
  rw [h.normal_formula ht hy hv w,he,mul_zero] at hw
  exact hw rfl

theorem Defining.normal_start (h : Defining I Y φ) (ht : 0 ∈ I) {ρ : ℝ}
    (hρ : 0 < ρ) (hi : Y 0 = circle ρ) (u : ℝ) :
    normalTrace φ Y u 0 < 0 := by
  have hy : DifferentiableAt ℝ (Y 0) u := by
    rw [hi]
    exact (velocity ρ u).differentiableAt
  have hn : 0 < ‖deriv (Y 0) u‖ := by rw [hi,velocity_norm hρ]; positivity
  refine lt_of_le_of_ne ?_ (h.normal_nonzero ht hy hn)
  by_contra! hp
  have hz : φ 0 (Y 0 u) = 0 := (h.trace _ ht _).mpr ⟨u,rfl⟩
  let v := left (deriv (Y 0) u)
  have he : v = (-(2*π)) • Y 0 u := by
    unfold v left
    rw [hi]
    exact circle_outward ρ u
  have hv := space_derivative (h.regular 0 ht u) v
  have h₀ : φ 0 (Y 0 u + (0:ℝ) • v) = 0 := by simpa using hz
  obtain ⟨s,hs,hs'⟩ := before_contact hv hp h₀ (show (-1:ℝ) < 0 by norm_num)
  have hr (w : ℝ) : ‖Y 0 w‖ = ρ := by rw [hi,circle_norm hρ]
  have hb := h.inside_start ht hρ hr _ hs'.le
  have ha : Y 0 u + s • v = (1+s*(-(2*π))) • Y 0 u := by
    rw [he,smul_smul,add_smul,one_smul]
  have hc : 0 < s*(-(2*π)) := mul_pos_of_neg_of_neg hs.2 (by
    exact neg_lt_zero.mpr (by positivity))
  rw [ha,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1+s*(-(2*π))),hr u] at hb
  nlinarith [mul_pos hc hρ]

/-- A regular family may be reparametrized tangentially. The only
time condition used for orientation is continuity of position and
spatial tangent along each fixed label. -/
theorem Defining.normal_inward (h : Defining I Y φ) {ρ : ℝ}
    (hρ : 0 < ρ) (hi : Y 0 = circle ρ) (ht : 0 ≤ t) (hI : Icc 0 t ⊆ I)
    (hy : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (Y s) u)
    (hv : ∀ s ∈ Icc 0 t, 0 < ‖deriv (Y s) u‖)
    (hc : ∀ s ∈ Icc 0 t, ContinuousAt (fun w => Y w u) s)
    (hd : ∀ s ∈ Icc 0 t, ContinuousAt (fun w => deriv (Y w) u) s) :
    normalTrace φ Y u t < 0 := by
  have hp : ContinuousOn (normalTrace φ Y u) (Icc 0 t) := by
    intro s hs
    have h₀ : ContinuousAt (fderiv ℝ (unpack φ)) ((fun w => (w,Y w u)) s) :=
      h.derivative s (hI hs) u
    have h₁ := h₀.comp (f := fun w => (w, Y w u)) (continuousAt_id.prodMk (hc s hs))
    have hc₀ : ContinuousAt (fun _ : ℝ => (0:ℝ)) s := continuousAt_const
    have h₂ := hc₀.prodMk (left_cont.continuousAt.comp (hd s hs))
    exact (h₁.clm_apply h₂).continuousWithinAt
  have ha := h.normal_start (hI (left_mem_Icc.mpr ht)) hρ hi u
  by_contra! he
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht hp
    (show (0:ℝ) ∈ Icc (normalTrace φ Y u 0) (normalTrace φ Y u t) from ⟨ha.le,he⟩)
  exact h.normal_nonzero (hI hs) (hy s hs) (hv s hs) hs'

#print axioms left_pair
#print axioms left_perp
#print axioms left_norm
#print axioms left_cont
#print axioms spatial_linear
#print axioms Defining.annihilate
#print axioms Defining.normal_formula
#print axioms Defining.normal_nonzero
#print axioms Defining.normal_start
#print axioms Defining.normal_inward

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
