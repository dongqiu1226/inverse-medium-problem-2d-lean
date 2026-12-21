import NextA1Single
import NextA3Measured

/-!
Pass from a single coefficient trajectory to every patch of its finite
cover. The spectral operators measuring a given patch may be different,
but the input multiplication is unique. Pick it directly from the two
coefficients, including when the finite family is empty.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter LongChain
open scoped Topology Real ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Nontrapping.ShellGain.Causal
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (ClassAt)
open Helmholtz.Data (Medium)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Elliptic (Reading)
open Helmholtz.ShortSymbol (Symbol principal)
open Helmholtz.WFA3 (LocalShort)
open EscapeGraph (integralRep)

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {l : Plane → ℝ}
    {a b S T A d k₀ c u J r R e τ h F C δ : ℝ} {L N : Symbol}
    {Z : Set Medium} {μ : Measure Plane} {i : ℝ → Subtype (nearClass Z δ)}
    {p : Subtype (nearClass Z δ)} {j : ℕ} {B : Fin j → Symbol}

theorem unique_weight {W V : Op} {g : Plane → ℂ} (hw : ActsBy W g) (hv : ActsBy V g) :
    W = V := by
  ext f : 1
  apply Lp.ext
  filter_upwards [hw f,hv f] with y hy hz
  exact hy.trans hz.symm

def StrongObserved (S : ℝ) (B : Fin j → Symbol) (χ : ℝ → ℝ) (m n : Plane → ℝ)
    (D : Operators) (μ : Measure Plane) (i : Subtype (nearClass Z δ)) (a b h C : ℝ)
    (A : Fin j → Op) : Prop :=
  ∃ (W : Op) (full Q : Fin j → Op), ActsBy W (Arc.gramWeight m n) ∧
    integralRep (∑ k, Q k) (Arc.outputKernel B χ m n h) ∧
    (∀ k, ∃ r : Reading D μ i.val (full k) W a b h C C,
      ∃ (w : Weights m) (z : Weights n), r.χ = χ ∧
        measuresRows χ (observedPair D S h (B k) (B k) w z) r.M) ∧
    ∀ k, ‖(full k - A k)-Q k‖ ≤ C*h^(3/4:ℝ)

theorem StrongObserved.forget {v u : Plane → ℝ} {A : Fin j → Op}
    (h₀ : StrongObserved S B χ v u D μ p a b h C A) :
    Late.Observed B χ v u D μ p a b h C A := by
  obtain ⟨W,F,Q,hw,hq,hr,hb⟩ := h₀
  exact ⟨W,F,Q,hw,hq,fun k => ⟨(hr k).choose⟩,hb⟩

theorem reading {Q V W : Op} {b₀ : Symbol} (hh : 0 < h)
    (h₁ : m h = smoothAt μ p.val.1.n h) (h₂ : n h = smoothAt μ p.val.2.n h)
    (he : MeasuredPair S b₀ b₀ D (m h) (n h) χ a b h F Q V)
    (hw : ActsBy W (Arc.gramWeight (m h) (n h))) (hf : F ≤ C) (hk : ∀ E, |χ E| ≤ C) :
    ∃ r : Reading D μ p.val Q W a b h C C,
      ∃ (w : Weights (m h)) (z : Weights (n h)), r.χ = χ ∧
        measuresRows χ (observedPair D S h b₀ b₀ w z) r.M := by
  obtain ⟨hv,g,hs,ht,hχ,hM,w,z,hobs⟩ := he
  have eq : V = W := unique_weight hv hw
  subst V
  refine ⟨⟨g,hM.trans (mul_le_mul_of_nonneg_left hf (by positivity)),?_,?_,?_⟩,w,z,hχ,hobs⟩
  · intro E _
    rw [hχ]
    exact hk E
  · rw [hs,h₁]
  rw [ht,h₂]

theorem finite_strong (pair : BilinearPlancherel) (P : Physics Y G D S k₀ A d)
    (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d) (O : MediumAt G U n d)
    (X : Leg D m χ «ω» L S a b T) (Y' : Leg D n χ «ω» N S a b T)
    (hc : 0 < c) (hu : c ≤ u) (hJ : 1 ≤ J)
    (hmed : ∀ᶠ h in 𝓝[>] (0:ℝ), Arc.Media (m h) (n h) c u J)
    (hid : ∀ᶠ h in 𝓝[>] (0:ℝ), m h = smoothAt μ (i h).val.1.n h ∧
      n h = smoothAt μ (i h).val.2.n h)
    (hB : ∀ k, Fits S (B k)) (hs : ∀ k, ∀ x ∈ footprint (B k), ‖x‖ ≤ 13/8)
    (hw : Arc.Windows B B χ) (loc : ∀ k, LocalShort m n χ (B k) (B k) τ)
    (hdiag : ∀ k C, 0 ≤ C → DiagonalEstimate m n (B k) (B k) χ «ω» a b C)
    (hl : plateau l (7/4) 2) (ha : ContDiff ℝ 1 α) (hz : shortWeight «ω» α 0 = 1)
    (ht : ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*π*τ) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ E,
      StrongObserved S B χ (m h) (n h) D μ (i h) a b h C
        (fun k => Late.lateOp m n (B k) (B k) L N χ «ω» α l h) := by
  classical
  have hpatch (k : Fin j) :
      ∃ F C : ℝ, 0 < F ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ Q V R : Op,
        MeasuredPair S (B k) (B k) D (m h) (n h) χ a b h F Q V ∧
        integralRep R (symbolKernel (principal (m h) (n h) (B k) (B k) χ) h) ∧
        ‖(Q-Late.lateOp m n (B k) (B k) L N χ «ω» α l h)-R‖ ≤ C*h^(3/4:ℝ) := by
    obtain ⟨r,R,e,hw'⟩ := hw k
    exact single pair P H M O X Y' hc hu hJ hmed (hB k) (hs k) hw' (loc k)
      (hdiag k) hl ha hz ht
  choose F C hF hC he using hpatch
  obtain ⟨q,hq⟩ := H.profile.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport
    H.profile.compact.norm
  let E := 1+‖χ q‖+∑ k, (F k+C k)
  have hf (k : Fin j) : 0 ≤ F k+C k := add_nonneg (hF k).le (hC k).le
  have ht' : 0 ≤ ∑ k, (F k+C k) := Finset.sum_nonneg (fun k _ => hf k)
  have hk (k : Fin j) : F k+C k ≤ ∑ t, (F t+C t) :=
    Finset.single_le_sum (fun t _ => hf t) (Finset.mem_univ k)
  refine ⟨E,by unfold E;positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr he,hmed,hid] with s hh he hv hi
  intro A hA
  unfold E at hA
  choose Q V R hq' hr hshort using he
  obtain ⟨W,_,hw⟩ := weight_map hv.leftCont hv.rightCont hc
    (fun x => (hv.left x).1) (fun x => (hv.right x).1)
  refine ⟨W,Q,R,hw,rep_sum (K:=fun k =>
    symbolKernel (principal (m s) (n s) (B k) (B k) χ) s) hr,?_,?_⟩
  · intro k
    refine reading hh hi.1 hi.2 (hq' k) hw ?_ ?_
    · linarith [hk k,hC k,norm_nonneg (χ q)]
    intro t
    exact (show |χ t| ≤ ‖χ q‖ from hq t).trans (by linarith)
  intro k
  have hb : C k ≤ A := by linarith [hk k,hF k,norm_nonneg (χ q)]
  exact (hshort k).trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg
    (show 0 < s from hh).le _))

theorem finite_observed (pair : BilinearPlancherel) (P : Physics Y G D S k₀ A d)
    (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d) (O : MediumAt G U n d)
    (X : Leg D m χ «ω» L S a b T) (Y' : Leg D n χ «ω» N S a b T)
    (hc : 0 < c) (hu : c ≤ u) (hJ : 1 ≤ J)
    (hmed : ∀ᶠ h in 𝓝[>] (0:ℝ), Arc.Media (m h) (n h) c u J)
    (hid : ∀ᶠ h in 𝓝[>] (0:ℝ), m h = smoothAt μ (i h).val.1.n h ∧
      n h = smoothAt μ (i h).val.2.n h)
    (hB : ∀ k, Fits S (B k)) (hs : ∀ k, ∀ x ∈ footprint (B k), ‖x‖ ≤ 13/8)
    (hw : Arc.Windows B B χ) (loc : ∀ k, LocalShort m n χ (B k) (B k) τ)
    (hdiag : ∀ k C, 0 ≤ C → DiagonalEstimate m n (B k) (B k) χ «ω» a b C)
    (hl : plateau l (7/4) 2) (ha : ContDiff ℝ 1 α) (hz : shortWeight «ω» α 0 = 1)
    (ht : ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*π*τ) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ E,
      Late.Observed B χ (m h) (n h) D μ (i h) a b h C
        (fun k => Late.lateOp m n (B k) (B k) L N χ «ω» α l h) := by
  obtain ⟨E,hE,he⟩ := finite_strong pair P H M O X Y' hc hu hJ hmed hid hB hs hw loc
    hdiag hl ha hz ht
  exact ⟨E,hE,he.mono fun _ h C hC => (h C hC).forget⟩

end Helmholtz.Nontrapping.ShellGain.Early
end
