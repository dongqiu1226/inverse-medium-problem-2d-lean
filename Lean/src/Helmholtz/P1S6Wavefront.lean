import Helmholtz.P1S6OutgoingAction

/-! Lemma 6.2, lines 2310–2332. Class C. Wavefront tests use the unmasked Weyl operator and polynomially bounded sequences. A smooth product cutoff detects every point of the strict incoming zone. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


def WF (A : Op ℂ LocalOp) (t : ℕ → ℝ) (u : ℕ → Waves area) : Set (ℂ × ℂ) :=
  {p | ¬ ∃ a : Slice ℂ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ a p ≠ 0 ∧
        Negligible t (fun i => realOp A (t i) a (u i))}

theorem closed_WF (A : Op ℂ LocalOp) (t : ℕ → ℝ) (u : ℕ → Waves area) :
    IsClosed (WF A t u) := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr ?_
  intro p hp
  obtain ⟨a,ha,hc,he,hn⟩ := not_not.mp hp
  filter_upwards [ha.continuous.continuousAt.eventually_ne he] with y hy
  exact fun h => h ⟨a,ha,hc,hy,hn⟩

def incomingZone : Set (ℂ × ℂ) :=
  {p | 2 < ‖p.1‖ ∧ ‖p.1‖ < 3 ∧ inner ℝ p.1 p.2 < -(1/20) ∧ ‖p.2‖ < 2}

set_option maxHeartbeats 1000000 in
theorem zone_bump {p : ℂ × ℂ} (hp : p ∈ incomingZone) :
    ∃ a : Slice ℂ, ContDiff ℝ ∞ a ∧ Active a ∧ a p ≠ 0 := by
  have h₁ : Continuous (fun p : ℂ × ℂ => ‖p.1‖) := continuous_fst.norm
  have h₂ : Continuous (fun p : ℂ × ℂ => ‖p.2‖) := continuous_snd.norm
  have h₃ : Continuous (fun p : ℂ × ℂ => inner ℝ p.1 p.2) := by fun_prop
  have ho : IsOpen incomingZone :=
    (isOpen_lt (continuous_const (y:=(2:ℝ))) h₁).inter
      ((isOpen_lt h₁ (continuous_const (y:=(3:ℝ)))).inter
        ((isOpen_lt h₃ (continuous_const (y:=-(1/20:ℝ)))).inter
          (isOpen_lt h₂ (continuous_const (y:=(2:ℝ))))))
  obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp ho p hp
  let b (x : ℂ) : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun q => b p.1 q.1 * b p.2 q.2,((b p.1).contDiff.comp contDiff_fst).mul
    ((b p.2).contDiff.comp contDiff_snd),?_,?_⟩
  · intro q hq
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hq
    have h (x y : ℂ) (h : b x y ≠ 0) : dist y x < r :=
      lt_of_not_ge fun hh => h ((b x).zero_of_le_dist hh)
    have hh : q ∈ incomingZone := he (by rw [Metric.mem_ball,Prod.dist_eq]
                                         exact max_lt (h _ _ h₁) (h _ _ h₂))
    exact ⟨hh.1.le,hh.2.1.le,hh.2.2.1.le,hh.2.2.2.le⟩
  have hh (x : ℂ) : b x x = 1 :=
    (b x).one_of_mem_closedBall (Metric.mem_closedBall_self (b x).rIn_pos.le)
  simp only [hh,one_mul]
  exact one_ne_zero


#print axioms WF
#print axioms closed_WF
#print axioms incomingZone
#print axioms zone_bump
end Cone
end Helmholtz.Instability.P1HS

