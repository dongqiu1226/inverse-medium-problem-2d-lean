import WindowFullStone

/-!
Lemmas 4.2 and 4.3. Maximal graphs in the physical complex L²
space. No spectral theorem is needed to identify the adjoint of a
multiplication operator. The definition below includes all domain
quantifiers. A self-adjoint graph is a graph equal to its adjoint.
The dense domain and nonnegative form are stated separately.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


abbrev Graph := Signal → Signal → Prop

def Adjoint (A : Graph) (x y : Signal) : Prop :=
  ∀ u v : Signal, A u v → inner ℂ v x = inner ℂ u y

def DenseInputs (A : Graph) : Prop :=
  ∀ x : Signal, ∃ u : ℕ → Signal, Tendsto u atTop (𝓝 x) ∧ ∀ j, ∃ v, A (u j) v

structure PositiveSA (A : Graph) : Prop where
  dense : DenseInputs A
  adjoint : ∀ x y, A x y ↔ Adjoint A x y
  nonnegative : ∀ x y, A x y → 0 ≤ (inner ℂ x y).re

def SymmetricMap (M : Op) : Prop :=
  ∀ x y, inner ℂ (M x) y = inner ℂ x (M y)

theorem inner_separates {x y : Signal}
    (h : ∀ z, inner ℂ z x = inner ℂ z y) : x = y := by
  have hz : inner ℂ (x-y) (x-y) = 0 := by
    rw [inner_sub_right,h,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

variable {A : Graph}

theorem graph_zero (ha : PositiveSA A) : A 0 0 := by
  rw [ha.adjoint]
  intro u v _
  simp

theorem graph_add (ha : PositiveSA A) {x y u v : Signal}
    (hx : A x y) (hu : A u v) : A (x+u) (y+v) := by
  rw [ha.adjoint]
  intro a b hab
  rw [inner_add_right,inner_add_right,(ha.adjoint _ _).mp hx a b hab,
    (ha.adjoint _ _).mp hu a b hab]

theorem graph_smul (ha : PositiveSA A) {x y : Signal}
    (c : ℂ) (hx : A x y) : A (c • x) (c • y) := by
  rw [ha.adjoint]
  intro a b hab
  rw [inner_smul_right,inner_smul_right,(ha.adjoint _ _).mp hx a b hab]

theorem graph_closed (ha : PositiveSA A)
    {u v : ℕ → Signal} {x y : Signal} (hu : Tendsto u atTop (𝓝 x))
    (hv : Tendsto v atTop (𝓝 y)) (h : ∀ n, A (u n) (v n)) : A x y := by
  rw [ha.adjoint]
  intro a b hab
  have hp : Tendsto (fun n => inner ℂ b (u n)) atTop (𝓝 (inner ℂ b x)) :=
    tendsto_const_nhds.inner hu
  have hq : Tendsto (fun n => inner ℂ a (v n)) atTop (𝓝 (inner ℂ a y)) :=
    tendsto_const_nhds.inner hv
  exact tendsto_nhds_unique hp (hq.congr' (Eventually.of_forall fun n =>
    ((ha.adjoint _ _).mp (h n) a b hab).symm))

theorem graph_unique (ha : PositiveSA A) {x y z : Signal}
    (hy : A x y) (hz : A x z) : y = z := by
  apply inner_separates
  intro w
  obtain ⟨u,hlim,hdom⟩ := ha.dense w
  have hp : Tendsto (fun n => inner ℂ (u n) y) atTop (𝓝 (inner ℂ w y)) :=
    hlim.inner tendsto_const_nhds
  have hq : Tendsto (fun n => inner ℂ (u n) z) atTop (𝓝 (inner ℂ w z)) :=
    hlim.inner tendsto_const_nhds
  refine tendsto_nhds_unique hp (hq.congr' (Eventually.of_forall fun n => ?_))
  obtain ⟨v,hv⟩ := hdom n
  exact ((ha.adjoint _ _).mp hz _ _ hv).symm.trans ((ha.adjoint _ _).mp hy _ _ hv)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ}

theorem symmetric_multiplier {M : Op} {m : Ω → ℂ} (rep : Mult Φ m M)
    (hm : ∀ x, conj (m x) = m x) : SymmetricMap M := by
  intro x y
  rw [← Φ.inner_map_map (M x) y,← Φ.inner_map_map x (M y),L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rep x,rep y] with ξ hx hy
  change Φ y ξ * conj (Φ (M x) ξ) = Φ (M y) ξ * conj (Φ x ξ)
  rw [hx,hy,map_mul,hm]
  ring

theorem spectral_symmetric {x y : Signal} (h : spectralGraph Φ E x y) :
    Adjoint (spectralGraph Φ E) x y := by
  intro u v hg
  rw [← Φ.inner_map_map v x,← Φ.inner_map_map u y,L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h,hg] with ξ hx hu
  change Φ x ξ * conj (Φ v ξ) = Φ y ξ * conj (Φ u ξ)
  rw [hx,hu,map_mul,Complex.conj_ofReal]
  ring

theorem cut_graph {P Q : Op} {r : ℝ}
    (hp : Mult Φ (energyMask E r) P) (hq : Mult Φ (clipped E r) Q) (f : Signal) :
    spectralGraph Φ E (P f) (Q f) := by
  filter_upwards [hp f,hq f] with ξ h₁ h₂
  rw [h₁,h₂]
  by_cases h : |E ξ| ≤ r <;> simp [energyMask,clipped,h]

theorem cut_adjoint {P Q : Op} {r : ℝ}
    (hp : Mult Φ (energyMask E r) P) (hq : Mult Φ (clipped E r) Q)
    {x y : Signal} (h : Adjoint (spectralGraph Φ E) x y) : Q x = P y := by
  have sp := symmetric_multiplier hp (by
    intro ξ
    unfold energyMask
    split_ifs <;> simp)
  have sq := symmetric_multiplier hq (by
    intro ξ
    unfold clipped
    split_ifs <;> simp)
  apply inner_separates
  intro w
  rw [← sq,← sp]
  exact h _ _ (cut_graph hp hq w)


/-- Maximality follows from testing at every integer cutoff. The
countable intersection here is essential for the pointwise step. -/
theorem spectral_maximal (onto : Function.Surjective Φ) (hE : Measurable E)
    {x y : Signal} (h : Adjoint (spectralGraph Φ E) x y) :
    spectralGraph Φ E x y := by
  have ht (n : ℕ) : ∀ᵐ ξ ∂μ, clipped E n ξ * Φ x ξ = energyMask E n ξ * Φ y ξ := by
    obtain ⟨P,Q,_,hp,_,hq⟩ := spectral_cutoffs onto hE n (by positivity)
    have he := cut_adjoint hp hq h
    filter_upwards [hq x,hp y] with ξ h₁ h₂
    rw [← h₁,← h₂,he]
  filter_upwards [ae_all_iff.mpr ht] with ξ hξ
  obtain ⟨n,hn⟩ := exists_nat_gt |E ξ|
  simpa only [clipped,energyMask,if_pos hn.le,one_mul] using (hξ n).symm

theorem spectral_dense (onto : Function.Surjective Φ) (hE : Measurable E) :
    DenseInputs (spectralGraph Φ E) := by
  choose P Q _hp cut _hq clip using fun j : ℕ => spectral_cutoffs onto hE j (by positivity)
  intro f
  exact ⟨fun n => P n f,cut_strong hE cut f,fun n => ⟨Q n f,cut_graph (cut n) (clip n) f⟩⟩

theorem spectral_form (hE : ∀ ξ, 0 ≤ E ξ)
    {x y : Signal} (h : spectralGraph Φ E x y) : 0 ≤ (inner ℂ x y).re := by
  let F := fun ξ => inner ℂ (Φ x ξ) (Φ y ξ)
  have hi : Integrable F μ := L2.integrable_inner (𝕜 := ℂ) (Φ x) (Φ y)
  rw [← Φ.inner_map_map x y,L2.inner_def]
  change 0 ≤ Complex.reCLM (∫ ξ, F ξ ∂μ)
  rw [← Complex.reCLM.integral_comp_comm hi]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h] with ξ hξ
  change 0 ≤ (Φ y ξ * conj (Φ x ξ)).re
  rw [hξ,mul_assoc,Complex.mul_conj]
  rw [← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_nonneg (hE ξ) (Complex.normSq_nonneg _)

theorem spectral_positiveSA (onto : Function.Surjective Φ) (hE : Measurable E)
    (hn : ∀ ξ, 0 ≤ E ξ) : PositiveSA (spectralGraph Φ E) where
  dense := spectral_dense onto hE
  adjoint := fun _ _ => ⟨spectral_symmetric,spectral_maximal onto hE⟩
  nonnegative := fun _ _ => spectral_form hn

/-- If B is a bounded symmetric isomorphism with symmetric inverse
T, the domain of the conjugated graph consists precisely of x such
that Bx is in the original domain. No domain invariance is assumed. -/
def sandwich (A : Graph) (B T : Op) : Graph := fun x y => A (B x) (T y)

theorem sandwich_adjoint {B T : Op} (hb : SymmetricMap B) (ht : SymmetricMap T)
    (bt : ∀ x, B (T x) = x) (tb : ∀ x, T (B x) = x) (x y : Signal) :
    Adjoint (sandwich A B T) x y ↔ Adjoint A (B x) (T y) := by
  constructor
  · intro h u v huv
    have h' : sandwich A B T (T u) (B v) := by
      rw [sandwich,bt,tb]
      exact huv
    have he := h _ _ h'
    rw [hb,ht] at he
    exact he
  · intro h u v huv
    have he := h (B u) (T v) huv
    rw [ht,tb,hb,bt] at he
    exact he

theorem sandwich_positiveSA (ha : PositiveSA A) {B T : Op}
    (hb : SymmetricMap B) (ht : SymmetricMap T)
    (bt : ∀ x, B (T x) = x) (tb : ∀ x, T (B x) = x) :
    PositiveSA (sandwich A B T) := by
  constructor
  · intro x
    obtain ⟨u,hu,hmem⟩ := ha.dense (B x)
    have hlim := (T.continuous.tendsto (B x)).comp hu
    rw [tb] at hlim
    refine ⟨fun n => T (u n),hlim,?_⟩
    intro n
    obtain ⟨v,hv⟩ := hmem n
    refine ⟨B v,?_⟩
    rw [sandwich,bt,tb]
    exact hv
  · intro x y
    rw [sandwich_adjoint hb ht bt tb]
    exact ha.adjoint _ _
  · intro x y h
    have hp := ha.nonnegative (B x) (T y) h
    rw [hb,bt] at hp
    exact hp

#print axioms inner_separates
#print axioms graph_zero
#print axioms graph_add
#print axioms graph_smul
#print axioms graph_closed
#print axioms graph_unique
#print axioms symmetric_multiplier
#print axioms spectral_symmetric
#print axioms cut_graph
#print axioms cut_adjoint
#print axioms spectral_maximal
#print axioms spectral_dense
#print axioms spectral_form
#print axioms spectral_positiveSA
#print axioms sandwich_adjoint
#print axioms sandwich_positiveSA

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
