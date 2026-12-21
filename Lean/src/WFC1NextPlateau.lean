import WFC1NextRound

/-! The phase domain uses the product sup norm. A radial bump on that
space need not be smooth. Take products of smooth scalar bumps instead. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
open Metric

def Plateau (U K : Set PhasePt) :=
  ∃ q : Slice ℂ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ U ∧
    ∀ x ∈ K, ∀ᶠ z in 𝓝 x, q z = 1

theorem Plateau.union {U K L : Set PhasePt} (hk : Plateau U K) (hl : Plateau U L) :
    Plateau U (K ∪ L) := by
  obtain ⟨f,hf,hcf,hs,hK⟩ := hk
  obtain ⟨g,hg,hcg,ht,hL⟩ := hl
  let q : Slice ℂ := fun x => f x + g x - f x*g x
  have hq : tsupport q ⊆ tsupport f ∪ tsupport g := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x hx
    by_contra h
    have h₁ : f x = 0 := by
      by_contra hf'
      exact h (Or.inl (subset_tsupport f hf'))
    have h₂ : g x = 0 := by
      by_contra hg'
      exact h (Or.inr (subset_tsupport g hg'))
    exact hx (by simp [q,h₁,h₂])
  refine ⟨q,(hf.add hg).sub (hf.mul hg),
    (hcf.isCompact.union hcg.isCompact).of_isClosed_subset (isClosed_tsupport _) hq,
    hq.trans (union_subset hs ht),?_⟩
  intro x hx
  rcases hx with h|h
  · filter_upwards [hK x h] with z hz
    simp [q,hz]
  · filter_upwards [hL x h] with z hz
    simp [q,hz]

theorem plateau {K U : Set PhasePt} (hk : IsCompact K) (hu : IsOpen U) (hh : K ⊆ U) :
    Plateau U K := by
  refine hk.induction_on (p:=Plateau U) ?_ ?_ ?_ ?_
  · have hz : tsupport (fun _ : PhasePt => (0:ℝ)) = ∅ := by simp [tsupport,Function.support]
    refine ⟨fun _ => 0,contDiff_const,?_,?_,by simp⟩
    · exact (show IsCompact (tsupport (fun _ : PhasePt => (0:ℝ))) by rw [hz]; exact isCompact_empty)
    · rw [hz]; exact empty_subset U
  · rintro L T ht ⟨q,hq,hc,hs,he⟩
    exact ⟨q,hq,hc,hs,fun x hx => he x (ht hx)⟩
  · exact fun _ _ => Plateau.union
  intro x hx
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (hh hx))
  let a : ContDiffBump x.1 := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let b : ContDiffBump x.2 := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let q : Slice ℂ := fun y => a y.1 * b y.2
  have hs : tsupport q ⊆ closedBall x r := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (show a y.1 * b y.2 ≠ 0 from hy)
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨le_of_not_gt fun h => h₁ (a.zero_of_le_dist h.le),
      le_of_not_gt fun h => h₂ (b.zero_of_le_dist h.le)⟩
  refine ⟨ball x (r/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),q,
    (a.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd),
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hr',?_⟩
  intro y hy
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hz
  exact (congrArg₂ (· * ·) (a.one_of_mem_closedBall hz.1.le)
    (b.one_of_mem_closedBall hz.2.le)).trans (one_mul _)

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
