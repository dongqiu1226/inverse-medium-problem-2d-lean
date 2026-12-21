import WFC0Window
import WFC2Slab

/-! main.tex 2509–2515, 2538–2540.
A finite symbol budget (Zworski, Chapters 4 and 8) suffices for the three
sequence hypotheses. The actual lens is used for both identifications.
Neither an HS generator bound nor a relation between frequency and N is
an input. The uncut calculus, disk definitions and free PDE data remain
explicit parameters, as do the identification of their physical models. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology ContDiff
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Strip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Member of the ordinary symbol class S(w). Only the first d
seminorms enter the operator bound. Higher derivatives may have
different bounds for every individual symbol. -/
def JetBox (w : ℂ × ℂ → ℝ) (d : ℕ) (C : ℝ) (a : Slice ℂ) : Prop :=
  SymbolSequence w (fun _ => a) ∧
    ∀ j ≤ d, ∀ x : ℂ × ℂ, ‖iteratedFDeriv ℝ j a x‖ ≤ C * w x

theorem common_box {w : ℂ × ℂ → ℝ} (hw : ∀ x, 0 ≤ w x)
    {a : ℕ → Slice ℂ} (ha : SymbolSequence w a) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, JetBox w d C (a i) := by
  have member (i : ℕ) : SymbolSequence w (fun _ => a i) := by
    refine ⟨fun _ => ha.1 i,?_⟩
    intro j
    obtain ⟨B,hB⟩ := ha.2 j
    exact ⟨B,fun _ => hB i⟩
  induction d with
  | zero =>
    obtain ⟨c,hc⟩ := ha.2 0
    refine ⟨max 1 c,zero_lt_one.trans_le (le_max_left _ _),fun i => ⟨member i,?_⟩⟩
    intro j hj x
    have : j = 0 := by omega
    subst j
    exact (hc i x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw x))
  | succ d ih =>
    obtain ⟨c,hc,h⟩ := ih
    obtain ⟨b,hb⟩ := ha.2 (d+1)
    refine ⟨max c b,hc.trans_le (le_max_left _ _),fun i => ⟨member i,?_⟩⟩
    intro j hj x
    rcases eq_or_lt_of_le hj with he | hl
    · subst j
      exact (hb i x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw x))
    · exact ((h i).2 j (Nat.le_of_lt_succ hl) x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw x))

abbrev DiskAct := Act (Waves area)

def FiniteComposition (w v : ℂ × ℂ → ℝ) (r : ℕ)
    (T : ℝ → Slice ℂ → Slice ℂ → DiskAct) : Prop :=
  ∃ d : ℕ, ∀ c b : ℝ, 0 < c → 0 < b → ∃ C : ℝ,
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ a f, JetBox w d c a → JetBox v d b f →
      ‖T t a f‖ ≤ C * t^r

theorem composition_sequence {w v : ℂ × ℂ → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x) {r : ℕ}
    {T : ℝ → Slice ℂ → Slice ℂ → DiskAct} (h : FiniteComposition w v r T) :
    BilinearSequence w v r T := by
  intro t ht hl a f ha hf
  obtain ⟨d,h⟩ := h
  obtain ⟨c,hc,ac⟩ := common_box hw ha d
  obtain ⟨b,hb,fb⟩ := common_box hv hf d
  obtain ⟨C,H⟩ := h c b hc hb
  refine ⟨C,?_⟩
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with i hi
  exact H (t i) (ht i) hi.le (a i) (f i) (ac i) (fb i)

variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    {F : ℝ → DiskOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ}
    {A : Op ℂ DiskAct} {P D : CompOp ℂ DiskAct}

structure WeylBounds (e : OrthonormalBasis (Fin 2) ℝ ℂ)
    (A : Op ℂ DiskAct) (P D : CompOp ℂ DiskAct) : Prop where
  left : ∀ r : ℕ, 0 < r →
    FiniteComposition orderTwo orderMinusTwo r (P1Flow.Model.defect e A P r)
  right : ∀ r : ℕ, 0 < r →
    FiniteComposition orderMinusTwo orderTwo r (P1Flow.Model.defect e A D r)
  zero : ∃ d : ℕ, ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ a : Slice ℂ, JetBox (fun _ => 1) d c a → ‖realOp A t a‖ ≤ C

theorem WeylBounds.sequences (w : WeylBounds e A P D) :
    LeftEstimate e A P ∧ RightEstimate e A D ∧ ZeroEstimate A := by
  have h₂ : ∀ x : ℂ × ℂ, 0 ≤ orderTwo x := by intro x; unfold orderTwo; positivity
  have hneg : ∀ x : ℂ × ℂ, 0 ≤ orderMinusTwo x := fun x => inv_nonneg.mpr (h₂ x)
  refine ⟨fun r hr => composition_sequence h₂ hneg (w.left r hr),
    fun r hr => composition_sequence hneg h₂ (w.right r hr),?_⟩
  intro t ht hl a ha
  obtain ⟨d,h⟩ := w.zero
  obtain ⟨c,hc,hb⟩ := common_box (fun _ => zero_le_one) ha d
  obtain ⟨C,hC⟩ := h c hc
  refine ⟨C,?_⟩
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with i hi
  exact hC (t i) (ht i) hi.le (a i) (hb i)

/-- Adapter into the joint odd/even window argument. All three
estimates use one uncut quantization and the same basis. -/
theorem WeylBounds.analytic (w : WeylBounds e A P D)
    (hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A)
    (hp : Position area coordinates A) (hd : WeylDefinitions A P D)
    (hB : Hankel.Outgoing B) (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k))
    (hfree : ∀ k : ℝ, 1 ≤ k → FreeSourceLaw k (F k)) :
    AnalyticInputs F B e A P D := by
  obtain ⟨hl,hr,hz⟩ := w.sequences
  exact ⟨hl,hr,hz,hw,hp,hd,hB,hj,hu,hf,hfree⟩

include lee in
theorem lens_generator {R p : ℕ} (h : LensData R p)
    (w : WeylBounds e A P D)
    (hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A)
    (hp : Position area coordinates A) (hd : WeylDefinitions A P D)
    (hB : Hankel.Outgoing B) (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k))
    (kMin : ℝ) (m : ℕ) :
    let M := diskModel h.model
    ∃ (L : ℕ) (C N₀ : ℝ), 0 < C ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k : ℝ, max 1 kMin ≤ k → ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
      let V := iteratedDeriv m (commonGenerator basis M F N k) b
      let S := commonScatter M F N k
      ‖V‖ ≤ C * k^(3/2 : ℝ) * N^L ∧
      includeHS basis V = iteratedDeriv m ((fun u => star (S u)) * deriv S) b ∧
      includeHS basis V = iteratedDeriv m (fieldGenerator M F N k) b := by
  let M := diskModel h.model
  obtain ⟨bg,hb,_⟩ := WFC1.disk_margin h
  obtain ⟨hl,hr,hz⟩ := w.sequences
  obtain ⟨L,C,N₀,hC,hN₀,bound⟩ :=
    common_growth basis M F lee e A P D bg hb hl hr hz hw hp hd hB hj hu hf kMin m
  obtain ⟨N₁,hN₁,profile⟩ := M.profile_margin bg hb
  refine ⟨L,C,max N₀ N₁,hC,hN₀.trans (le_max_left _ _),?_⟩
  intro N hN k hk b hβ
  have hn := (le_max_right _ _).trans hN
  have hk' := (le_max_left _ _).trans hk
  exact ⟨bound N ((le_max_left _ _).trans hN) k hk b hβ,
    field_jets basis M F N k hk' hj hu (hf k hk').1 (hf k hk').2
      (fun u hu' => profile N hn u hu'.le) b (opened_mem N b (hN₁.trans hn) hβ) m⟩
end Helmholtz.Instability.P1HS.Cone
end
