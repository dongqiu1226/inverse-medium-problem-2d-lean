import NextA2Model

/-! The sum of the coarea symbols and its left inverse are restrictions
of fixed smooth functions on parameter space. Whereas ellipticity is
local, all bounds on the extended symbols hold globally. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set Filter Metric Helmholtz.P1S4Joint Helmholtz.P1S4Regular Helmholtz.ShortSymbol
open scoped Topology ContDiff

variable {ρ : ℝ → ℝ} {l u L c : ℝ} {m n : Plane → ℝ} {N : ℕ}
  {B D : Fin N → Symbol} {χ : ℝ → ℝ} {θ t : Plane → ℂ}

def Windows (B D : Fin N → Symbol) (χ : ℝ → ℝ) :=
  ∀ j, ∃ r R a : ℝ, Cutoffs (B j) (D j) χ r R a

def total (ρ : ℝ → ℝ) (B D : Fin N → Symbol) (χ : ℝ → ℝ) (p : Space) :=
  ∑ j, amp ρ (B j) (D j) χ p

def sumSymbol (m n : Plane → ℝ) (B D : Fin N → Symbol) (χ : ℝ → ℝ) (x z : Plane) :=
  (massSymbol m n B D χ x z:ℂ)

def inverseSymbol (m n : Plane → ℝ) (B D : Fin N → Symbol) (χ : ℝ → ℝ)
    (θ t : Plane → ℂ) :=
  quotient (massSymbol m n B D χ) (inputWeight m n) θ t

def inverseModel (ρ : ℝ → ℝ) (B D : Fin N → Symbol) (χ : ℝ → ℝ)
    (θ t : Plane → ℂ) (r : ℝ → ℝ) (p : Space) :=
  θ p.1.2 * t p.2 *
    ((pairCut ρ p.1.1 * r (total ρ B D χ p * weightExt ρ p.1.1) : ℝ) : ℂ)

theorem finite_support {X : Type*} [TopologicalSpace X] [T2Space X] (f : Fin N → X → ℝ)
    (hf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i, f i x) := by
  classical
  suffices ∀ s : Finset (Fin N), HasCompactSupport (fun x => ∑ i ∈ s, f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    apply HasCompactSupport.intro (isCompact_empty : IsCompact (∅ : Set X))
    simp
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha,Pi.add_def] using (hf a).add ih

theorem total_smooth (hr : RangeCut ρ l u) (hw : Windows B D χ) :
    ContDiff ℝ ∞ (total ρ B D χ) := by
  apply ContDiff.sum
  intro j _
  obtain ⟨_,_,_,hj⟩ := hw j
  exact amp_smooth hr hj

theorem total_compact (hr : RangeCut ρ l u) (hw : Windows B D χ) :
    HasCompactSupport (total ρ B D χ) := by
  apply finite_support (fun j => amp ρ (B j) (D j) χ)
  intro j
  obtain ⟨_,_,_,hj⟩ := hw j
  exact amp_compact hr hj

theorem total_at (hr : RangeCut ρ l u) (hv : Values m n l u)
    (B D : Fin N → Symbol) (χ : ℝ → ℝ) (x z : Plane) :
    total ρ B D χ (sampleAt m n x,z) = massSymbol m n B D χ x z :=
  Finset.sum_congr rfl (fun j _ => amp_at hr hv (B j) (D j) χ x z)

theorem sum_template (hr : RangeCut ρ l u) (hw : Windows B D χ) :
    Template (fun p => (total ρ B D χ p:ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp (total_smooth hr hw),
    (total_compact hr hw).comp_left Complex.ofReal_zero⟩

theorem sum_at (hr : RangeCut ρ l u) (hv : Values m n l u)
    (B D : Fin N → Symbol) (χ : ℝ → ℝ) :
    Template.fiber (fun p => (total ρ B D χ p:ℂ)) ∘ sampleAt m n = sumSymbol m n B D χ := by
  funext x z
  exact congrArg Complex.ofReal (total_at hr hv _ _ _ _ _)

theorem mass_slice (hr : RangeCut ρ l u) (hw : Windows B D χ) (hv : Values m n l u)
    (x : Plane) :
    ContDiff ℝ ∞ (massSymbol m n B D χ x) ∧ HasCompactSupport (massSymbol m n B D χ x) := by
  rw [show massSymbol m n B D χ x = fun z => total ρ B D χ (sampleAt m n x,z) from
    funext fun z => (total_at hr hv B D χ x z).symm]
  refine ⟨(total_smooth hr hw).comp (contDiff_const.prodMk contDiff_id),?_⟩
  apply HasCompactSupport.intro ((total_compact hr hw).isCompact.image continuous_snd)
  intro z hz
  by_contra hn
  exact hz ⟨(sampleAt m n x,z),subset_tsupport _ hn,rfl⟩

theorem inverse_template {r : ℝ → ℝ} (hr : RangeCut ρ l u) (hw : Windows B D χ)
    (hθ : ContDiff ℝ ∞ θ) (hθ' : HasCompactSupport θ)
    (ht : ContDiff ℝ ∞ t) (ht' : HasCompactSupport t) (hs : ContDiff ℝ ∞ r) :
    Template (inverseModel ρ B D χ θ t r) := by
  have hf : ContDiff ℝ ∞ (fun p : Space => p.1.1) := contDiff_fst.comp contDiff_fst
  refine ⟨((hθ.comp (contDiff_snd.comp contDiff_fst)).mul (ht.comp contDiff_snd)).mul
    (Complex.ofRealCLM.contDiff.comp ((hr.pair_smooth.comp hf).mul
      (hs.comp ((total_smooth hr hw).mul (hr.weight_smooth.comp hf))))),?_⟩
  apply compact_split hr.pair_compact.isCompact (hθ'.isCompact.prod ht'.isCompact)
  intro p hp
  refine ⟨subset_tsupport _ ?_,subset_tsupport _ ?_,subset_tsupport _ ?_⟩
  · intro he
    simp [inverseModel,he] at hp
  · intro he
    simp [inverseModel,he] at hp
  intro he
  simp [inverseModel,he] at hp

theorem inverse_at {r : ℝ → ℝ} (hr : RangeCut ρ l u) (hv : Values m n l u)
    (hs : ∀ y, c ≤ y → r y = y⁻¹)
    (hp : PositiveOnShell (massSymbol m n B D χ) (inputWeight m n) θ t c) :
    Template.fiber (inverseModel ρ B D χ θ t r) ∘ sampleAt m n =
      inverseSymbol m n B D χ θ t := by
  funext x z
  have he : weightExt ρ (samplePair m n x) = inputWeight m n x :=
    congrFun (hr.weight_sample hv) x
  change θ x * t z * ((pairCut ρ (samplePair m n x) *
    r (total ρ B D χ (sampleAt m n x,z)*weightExt ρ (samplePair m n x)):ℝ):ℂ) =
    θ x * t z / ((massSymbol m n B D χ x z * inputWeight m n x:ℝ):ℂ)
  rw [hr.pair_one hv,one_mul,total_at hr hv,he]
  by_cases hx : θ x = 0
  · simp [hx]
  by_cases hz : t z = 0
  · simp [hz]
  rw [hs _ (hp x hx z (subset_tsupport t hz)),Complex.ofReal_inv,div_eq_mul_inv]

end Helmholtz.Nontrapping.ShellGain.Arc
end
