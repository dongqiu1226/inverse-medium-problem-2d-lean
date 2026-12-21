import Helmholtz.P1S4ZoomEnergy
import Helmholtz.P1S4FixedRow
import Helmholtz.P1S4ScreenRow

/-! Lemma 4.4, C. Uniform symbol derivatives follow by
restricting one fixed compact smooth function to an affine
slice. No differentiability in the track variable is needed. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual
open scoped Real ContDiff
namespace Helmholtz.P1S4Local

variable {R D κ : ℝ} {b : Symbol}

theorem affine_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} (hc : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (L : Pair →L[ℝ] E)
    (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ y : E, ∀ z : Pair,
      ‖iteratedFDeriv ℝ j (fun p => g (y + L p)) z‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := P1S4Short.bounded_cutoff (hk.iteratedFDeriv (𝕜:=ℝ) j)
    ((contDiff_infty.mp hc j).continuous_iteratedFDeriv le_rfl)
  refine ⟨1+C*‖L‖^j,by positivity,?_⟩
  intro y z
  have hd : ContDiff ℝ ∞ (fun x => g (y+x)) := hc.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ j ((fun x => g (y+x)) ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (i:=j) hd z
    (WithTop.coe_le_coe.mpr (show (j:ENat) ≤ ⊤ from le_top)),iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (mul_le_mul_of_nonneg_right (hb (y+L z)) (pow_nonneg (norm_nonneg L) j)).trans
      (le_add_of_nonneg_left zero_le_one)

def parent (b : Symbol) (κ : ℝ) (u : Pair × Plane) : ℂ :=
  ↑(cutoff 0 κ u.2 * b u.1.1 u.1.2)

def sectionMap : Pair →L[ℝ] Pair × Plane :=
  ((0 : Pair →L[ℝ] Plane).prod (snd ℝ Plane Plane)).prod (fst ℝ Plane Plane)

def offset (p : Site R D) : Pair × Plane := ((p.x,0),-p.center)

theorem parent_reg (hb : Pure b) (hk : 0 < κ) :
    ContDiff ℝ ∞ (parent b κ) ∧ HasCompactSupport (parent b κ) := by
  have h : ContDiff ℝ ∞ (cutoff 0 κ) := by
    rw [cutoff,dif_pos hk]
    exact (bump hk 0).contDiff
  refine ⟨Complex.ofRealCLM.contDiff.comp
    ((h.comp contDiff_snd).mul (hb.smooth.comp contDiff_fst)),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    (hb.compact.isCompact.prod (isCompact_closedBall (0:Plane) (2*κ)))
  intro z hz
  have hn : cutoff 0 κ z.2 * b z.1.1 z.1.2 ≠ 0 :=
    fun he => hz (by simp [parent,he])
  refine ⟨subset_tsupport (Function.uncurry b) (right_ne_zero_of_mul hn),?_⟩
  rw [mem_closedBall]
  exact le_of_not_ge (fun ht => left_ne_zero_of_mul hn (cutoff_zero hk ht))

theorem section_eq (p : Site R D) (b : Symbol) (κ : ℝ) :
    initial p b κ = fun z => parent b κ (offset p + sectionMap z) := by
  funext z
  change ↑(cutoff p.center κ z.1 * b p.x z.2) =
    (↑(cutoff 0 κ (-p.center+z.1) * b (p.x+0) (0+z.2)):ℂ)
  rw [add_zero,zero_add]
  by_cases hk : 0 < κ
  · simp only [cutoff,dif_pos hk,ContDiffBump.toFun,Function.comp_apply,bump,neg_zero,add_zero,
      sub_eq_add_neg,add_comm]
  simp [cutoff,hk]

#print axioms affine_jet
#print axioms parent_reg
#print axioms section_eq
end Helmholtz.P1S4Local
end

/-! Lemma 4.4, C. The sliced symbol is a genuine cutoff in
the original left quantization. Both support conditions and
every derivative bound are uniform in the track. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Mode
open scoped Real ContDiff
namespace Helmholtz.P1S4Local

variable {R D κ e : ℝ} {b : Symbol}

def gate (p : Site R D) (b : Symbol) (κ e : ℝ) :=
  truncate p.center κ * projection b e p.x

theorem gate_apply (p : Site R D) (hb : Pure b) (hk : 0 < κ) (he : 0 < e) (f : State) :
    ∀ᵐ x ∂volume,
      let g := fun ξ : Plane => mode x ξ * initial p b κ (x,(2*π*e) • ξ) * (𝓕 f : State) ξ
      Integrable g ∧ gate p b κ e f x = ∫ ξ, g ξ := by
  obtain ⟨hc,hs⟩ := regular_screen hb he p.x
  have hA : MemLp (fun ξ => (screen b e p.x ξ:ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hc).memLp_of_hasCompactSupport (hs.comp_left Complex.ofReal_zero)
  let F := (𝓕 (projection b e p.x f) : State)
  have h₁ := projection_action hb he p.x f
  have hi : Integrable (⇑F) := (hA.integrable_mul (Lp.memLp (𝓕 f : State))).congr (by
    filter_upwards [h₁] with ξ hξ using hξ.symm)
  have hinv := P1Quarter.inverse_rep F hi
  unfold F at hinv
  rw [fourierInv_fourier_eq] at hinv
  filter_upwards [hinv,cutoff_mult hk p.center (projection b e p.x f)] with x hx hu
  let a := (cutoff p.center κ x:ℂ)
  let v := fun ξ => mode x ξ * initial p b κ (x,(2*π*e) • ξ) * (𝓕 f : State) ξ
  have hv : (fun ξ => a * (mode x ξ * F ξ)) =ᵐ[volume] v := by
    filter_upwards [h₁] with ξ hξ
    simp only [F,hξ,screen,v,initial,Complex.ofReal_mul,a]
    ring
  constructor
  · refine (Integrable.const_mul ?_ a).congr hv
    exact hi.norm.mono' ((mode_continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hi.1)
       (Eventually.of_forall fun ξ => by simp [mode_norm])
  change truncate p.center κ (projection b e p.x f) x = _
  rw [hu,hx,Real.fourierInv_eq,← integral_const_mul,← integral_congr_ae hv]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [mode,Circle.smul_def,smul_eq_mul,real_inner_comm ξ,a,F]

theorem initial_support (p : Site R D) (hb : Pure b) (hk : 0 < κ) :
    tsupport (initial p b κ) ⊆ closedBall (0:Plane) (1+2*κ) ×ˢ
      (Prod.snd '' tsupport (Function.uncurry b)) := by
  apply closure_minimal _ (isClosed_closedBall.prod
    (hb.compact.isCompact.image continuous_snd).isClosed)
  intro z hz
  have hn : cutoff p.center κ z.1 * b p.x z.2 ≠ 0 :=
    fun he => hz (by simp [initial,he])
  have hx := lt_of_not_ge (fun ht => left_ne_zero_of_mul hn (cutoff_zero hk ht))
  refine ⟨mem_closedBall.mpr ?_,(p.x,z.2),
    subset_tsupport (Function.uncurry b) (right_ne_zero_of_mul hn),rfl⟩
  have ht := dist_triangle z.1 p.center 0
  rw [dist_zero_right,dist_zero_right] at ht
  rw [dist_zero_right]
  linarith [p.center_norm]

theorem gate_cutoff (p : Track R D) (hb : Pure b) (hk : 0 < κ) :
    Cutoff (fun e => initial (p e) b κ) (fun e => gate (p e) b κ e) := by
  obtain ⟨hc,hs⟩ := parent_reg hb hk
  refine ⟨⟨_,isCompact_closedBall (0:Plane) (1+2*κ),?_⟩,?_,Or.inl
    ⟨⟨_,hb.compact.isCompact.image continuous_snd,?_⟩,?_⟩⟩
  · refine Eventually.of_forall fun e => ⟨?_,fun _ h => (initial_support (p e) hb hk h).1⟩
    simp only [section_eq]
    exact hc.comp (contDiff_const.add sectionMap.contDiff)
  · intro j
    obtain ⟨C,hC,hb'⟩ := affine_jet hc hs sectionMap j
    refine ⟨C,hC,Eventually.of_forall fun e z => ?_⟩
    simp only [section_eq]
    exact hb' _ _
  · exact Eventually.of_forall fun e _ h => (initial_support (p e) hb hk h).2
  · filter_upwards [self_mem_nhdsWithin] with e he f
    exact gate_apply (p e) hb hk he f

#print axioms gate_apply
#print axioms initial_support
#print axioms gate_cutoff
end Helmholtz.P1S4Local
end

/-! Lemma 4.4, C. The final cutoff is purely spatial and
meets the second alternative in the original definition. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces
open scoped ContDiff
namespace Helmholtz.P1S4Local

theorem final_cutoff {κ : ℝ} (hk : 0 < κ) :
    Cutoff (fun _ => final κ) (fun _ => truncate 0 κ) := by
  let g := fun x => (cutoff 0 κ x:ℂ)
  have hc : ContDiff ℝ ∞ g := by
    unfold g
    rw [cutoff,dif_pos hk]
    exact Complex.ofRealCLM.contDiff.comp (bump hk 0).contDiff
  have hs : HasCompactSupport g := by
    unfold g
    rw [cutoff,dif_pos hk]
    exact (bump hk 0).hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨⟨_,isCompact_closedBall (0:Plane) (3*κ),?_⟩,?_,Or.inr ?_⟩
  · refine Eventually.of_forall fun _ => ⟨hc.comp contDiff_fst,fun z hz => ?_⟩
    rw [mem_closedBall,dist_zero_right]
    exact final_near hk ⟨z,hz,by simpa using hk⟩
  · intro j
    obtain ⟨C,hC,hj⟩ := affine_jet hc hs (fst ℝ Plane Plane) j
    refine ⟨C,hC,Eventually.of_forall fun _ z => ?_⟩
    simpa only [zero_add] using! hj 0 z
  exact Eventually.of_forall fun _ => ⟨fun _ => rfl,cutoff_mult hk 0⟩

#print axioms final_cutoff
end Helmholtz.P1S4Local
end
