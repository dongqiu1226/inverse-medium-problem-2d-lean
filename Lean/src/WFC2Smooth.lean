import WFC2Resolvent

/-! TeX 2281–2295 and 2489–2509, C. Hilbert–Schmidt smoothness of
the stationary displacement itself, in the open slab used for 6.3. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real ComplexConjugate Topology
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace
namespace Cone
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    (M : Model ℂ) (N k : ℝ) (F : DiskOp)

theorem sandwich_smooth {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : ℝ → X →L[ℝ] X)
    (Q L : X →L[ℝ] X) (U : X) (pair : X →L[ℝ] X →L[ℝ] Y)
    {s : Set ℝ} {j : ℕ} (hG : ContDiffOn ℝ j G s) :
    ContDiffOn ℝ j (fun t : ℝ =>
      (k^2:ℝ) • pair U ((L + t • Q) (U + G t ((L + t • Q) U)))) s := by
  let V := fun t : ℝ => L + t • Q
  have hV : ContDiffOn ℝ j V s :=
    contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)
  have hW : ContDiffOn ℝ j (fun t => V t (U + G t (V t U))) s :=
    hV.clm_apply ((contDiffOn_const (c:=U)).add (hG.clm_apply
      (hV.clm_apply (contDiffOn_const (c:=U)))))
  exact (contDiffOn_const (c:=(k^2:ℝ))).smul ((pair U).contDiff.comp_contDiffOn hW)

set_option maxHeartbeats 1800000 in
theorem smooth_lift {X Y : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (b : HilbertBasis ι ℂ X) (G : ℝ → Act Y) (Q L : Act Y) (U : Columns ι Y)
    {O : Set ℝ} (ho : IsOpen O)
    (hg : ∀ t ∈ O, ∀ s ∈ O, ∀ y, G s y - G t y = (s-t) • G t (Q (G s y)))
    (j : ℕ) :
    ∃ f : ℝ → Columns ι X, ContDiffOn ℝ j f O ∧ ∀ t,
      includeHS b (f t) = ((k:ℂ)^2*gamma) • ((includeHS b U)† ∘L
        ((L+t • Q) ∘L (includeHS b U + G t ∘L ((L+t • Q) ∘L includeHS b U)))) := by
  let V := fun t : ℝ => realAction b L + t • realAction b Q
  have hG := resolvent_smooth (fun s => realAction b (G s)) (realAction b Q)
    ho (lift_res b G Q hg) j
  obtain ⟨pair,hpair,_,_⟩ := normalized (Y:=Y) b
  let W := fun t : ℝ => V t (U + realAction b (G t) (V t U))
  have h := sandwich_smooth k _ (realAction b Q) (realAction b L) U pair hG
  refine ⟨fun t => (k^2:ℝ) • pair U (W t),h,?_⟩
  intro t
  have hw : includeHS b (W t) = (L+t • Q) ∘L
      (includeHS b U + G t ∘L ((L+t • Q) ∘L includeHS b U)) := by
    unfold W V
    rw [action_affine]
    change includeHS b (action b (L+t • Q)
      (U + action b (G t) (action b (L+t • Q) U))) = _
    rw [action_eq,map_add,action_eq,action_eq]
  erw [map_smul,hpair U (W t),hw,← Complex.coe_smul (k^2:ℝ),Complex.ofReal_pow,← mul_smul]

set_option maxHeartbeats 1800000 in
theorem matrixHS_smooth (hk : 1 ≤ k) (hd : GPSDirect k⁻¹ F)
    (hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u)) (j : ℕ) :
    ContDiffOn ℝ j (matrixHS basis M N k F) (opened N) := by
  obtain ⟨U,hU,_⟩ := incident_columns area coordinates k basis
  obtain ⟨f,hf,hs⟩ := smooth_lift k basis (mediumGreen M N F) (waveOp area coordinates M N)
    (baseOp area coordinates M) U (opened_open N) (physical_resolvent M N k F hk hd hv) j
  apply hf.congr
  intro t _
  apply faithful basis
  rw [matrixHS_eq,scatter,inv_inv,stationary,add_sub_cancel_left,hs t,hU] <;> rfl

#print axioms sandwich_smooth
#print axioms smooth_lift
#print axioms matrixHS_smooth
end Cone
end Helmholtz.Instability.P1HS