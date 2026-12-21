import CoUniformPatch

/- Paper 1047–1059. The only non-classical rate hypotheses in
smooth_from_flow are marked 42,43,44. They refer to the time kernel,
not to a smoothed or original angular bound. Constants are chosen
after each spatial-momentum cutoff and before q. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

open scoped ContDiff

def compactSymbol (p : Sym) := ContDiff ℝ ∞ p ∧ HasCompactSupport p
def admissible (A : Mask) :=
  ContDiff ℝ ∞ A.1 ∧ HasCompactSupport A.1 ∧ compactSymbol A.2
def full (A : Mask) : Sym := fun z => A.1 z.1 + A.2 z

theorem spatial_adm {p : Sym} (hp : compactSymbol p) : admissible (spatialPatch p) :=
  ⟨contDiff_const,HasCompactSupport.zero,hp⟩

theorem residual_adm {I : Finset Phase} {f : Phase → Sym} {«λ₀» : Spatial}
    (hc : ContDiff ℝ ∞ «λ₀») (hl : HasCompactSupport «λ₀»)
    (hp : ∀ i ∈ I, compactSymbol (f i)) :
    admissible (residual «λ₀» (∑ i ∈ I, f i)) := by
  have hd : ContDiff ℝ ∞ (∑ i ∈ I, f i) := by
    simp only [show (∑ i ∈ I, f i) = fun z => ∑ i ∈ I, f i z from
      funext (fun z => Finset.sum_apply _ _ _)]
    exact ContDiff.sum (fun i hi => (hp i hi).1)
  have hs : HasCompactSupport (∑ i ∈ I, f i) := by
    classical
    clear hd
    induction I using Finset.induction_on with
    | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : Sym))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hp i (Finset.mem_insert_self _ _)).2.add
        (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))
  exact ⟨hc,hl,hd.neg,hs.neg⟩

variable {α ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {h k : α → ℝ} {x : α → Plane} {m : α → Medium} {r : α → RowFamily}
    {κ : Kernel} {S : α → Kernel} {U : α → Evol} {F : ι → ℝ → Phase → Phase}
    {χ omegaCut : ℝ → ℝ} {«λ₀» : Spatial} {a b d D e E L T τ B : ℝ}

theorem smooth_from_flow
    (partition : smoothCover)
    (hd : 0 < d) (he : 0 < e) (hτ : 0 < τ) (ht : 0 ≤ T) (hB : 0 ≤ B)
    (ha : 0 < a) (hh : ∀ q, 0 < h q) (hl : ∀ q, a ≤ h q*k q)
    (hu : ∀ q, h q*k q ≤ b) (hm : ∀ q y, d ≤ m q y ∧ m q y ≤ D)
    (hc : ContDiff ℝ ∞ «λ₀») (hx : ∀ q, «λ₀» (x q) = 1)
    (hcutoff : tsupport «λ₀» ⊆ closedBall (0:Plane) L)
    (hF : Continuous (fun v : ι × ℝ × Phase => F v.1 v.2.1 v.2.2))
    (hz : ∀ i z, F i 0 z = z) (hadd : ∀ i z s t, F i (s+t) z = F i s (F i t z))
    (hesc : ∀ i z, 0 < ‖z.2‖ → escapesFuture (F i) z)
    (hχ : ∀ u ∈ Icc (a^2) (b^2), χ u = 1)
    (homegaCut : ∀ t : ℝ, T ≤ |t| → omegaCut t = 0)
    (hb : ∀ t ∈ Icc (-T) T, |omegaCut t| ≤ B)
    (hraw : ∀ q y z, gram (weighted (m q) (r q) y) (weighted (m q) (r q) z) =
      ((4*Real.pi*(h q)^2:ℝ):ℂ)*S q y z)
    (hξ : ∀ p, compactSymbol p → ∀ q y,
      Integrable (fun ξ : Plane => phaseFactor (h q) (x q) y ξ * (p (x q,ξ):ℂ)))
    (hrow : ∀ p, compactSymbol p → ∀ q,
      Integrable (rightRow (h q) κ p (weighted (m q) (r q)) (x q)))
    (hint : ∀ A, admissible A → ∀ q, IntervalIntegrable
      (fun t => timeWeight (h q) ((h q*k q)^2) omegaCut t *
        localized (h q) κ A (U q) t (x q) (x q)) volume (-T) T)
    (hadj : ∀ A, admissible A → ∀ q t, localized (h q) κ A (U q) (-t) (x q) (x q) =
      conj (localized (h q) κ A (U q) t (x q) (x q)))
    (time43 : ∀ A, admissible A → asymptotic h (fun C q =>
      spectralTime C (h q) ((h q*k q)^2) χ omegaCut (twoSides (h q) κ A (x q) (S q))
        (localized (h q) κ A (U q)) (x q)))
    (prop42 : ∀ p, compactSymbol p → enlargedGap F τ T p → asymptotic h (fun C q =>
      longDecay C (h q) τ T (localized (h q) κ (spatialPatch p) (U q)) (x q)))
    (off42 : ∀ A, admissible A → complementAway d D e E (full A) →
      asymptotic h (fun C q =>
        longDecay C (h q) 0 T (localized (h q) κ A (U q)) (x q)))
    (rapid44 : ∀ p, compactSymbol p →
      tsupport p ⊆ phaseRegion (L+1) (Real.sqrt (e*d)/2) (Real.sqrt (E*D)+1) →
      coneSupport p → asymptotic h (fun C q =>
      shortPair C (h q) τ (localized (h q) κ (spatialPatch p) (U q)) (x q))) :
    boundedFamily h (fun q => ‖r q (x q)‖) := by
  obtain ⟨I,f,hf,hoff⟩ := patch_family partition hd he hτ hc hcutoff hF hz hadd hesc
  let w := fun q => weighted (m q) (r q)
  let A := fun i => spatialPatch (f i)
  let Z := residual «λ₀» (∑ i ∈ I, f i)
  have hp (i : Phase) (hi : i ∈ I) : compactSymbol (f i) :=
    ⟨(hf i hi).1,(hf i hi).2.1⟩
  have hZ : admissible Z := residual_adm hc
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hcutoff) hp
  have hZe : complementAway d D e E (full Z) := by
    have eZ : full Z = complementSymbol «λ₀» (∑ i ∈ I, f i) := by
      funext z; simp [full,Z,residual,complementSymbol,sub_eq_add_neg]
    rw [eZ]; exact hoff
  have hband (q : α) := hχ _ (band_energy ha (hh q) (hl q) (hu q)).1
  apply uniform_rows (I:=I)
    (f:=fun i q => applyMask (h q) κ (A i) (w q) (x q))
    (c:=fun q => applyMask (h q) κ Z (w q) (x q)) (m:=fun q => m q (x q))
    hd (fun q => (hm q _).1)
  · intro i hi
    have ha' := spatial_adm (hp i hi)
    exact patch_uniform hh hB ht homegaCut hband hb (hrow _ (hp i hi)) hraw
      (hint _ ha') (hadj _ ha') (time43 _ ha')
      (main_branch hh (rapid44 _ (hp i hi) (hf i hi).2.2.1 (hf i hi).2.2.2.1)
        (prop42 _ (hp i hi) (hf i hi).2.2.2.2))
  · exact patch_uniform (τ:=τ) hh hB ht homegaCut hband hb (hrow _ hZ.2.2) hraw (hint Z hZ)
      (hadj Z hZ) (time43 Z hZ) (exceptional_branch (off42 Z hZ hZe))
  intro q
  exact exact_partition (w:=w q) (f:=f) (I:=I) (hx q) (fun y i hi => hξ _ (hp i hi) q y)
    (fun i hi => hrow _ (hp i hi) q)

#print axioms spatial_adm
#print axioms residual_adm
#print axioms smooth_from_flow
end Helmholtz.Paper.SmoothRows
end
