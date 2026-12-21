import Helmholtz.P1S4Graph
import Helmholtz.P1S4Energy

/-! Lemmas 4.2 and 4.7, C. From uniqueness at positive energy to
a full continuous Hamiltonian flow, with reversal and the group law.
The zero-momentum case follows from conservation, not extra uniqueness. -/
noncomputable section
open Set Filter Helmholtz.Interfaces Helmholtz.P1Path
open scoped Topology
namespace Helmholtz.P1S4Flow

variable {a : Data.Plane → ℝ}

def Complete (a : Data.Plane → ℝ) : Prop := ∀ z, ∃! u, Trajectory a z u

theorem entire (ha : Differentiable ℝ a) (hp : ∀ x, 0 < a x)
    (h : ∀ z : Pair, 0 < ‖z.2‖^2 / a z.1 → ∃! u, Trajectory a z u) : Complete a := by
  intro z
  by_cases hz : z.2 = 0
  · refine ⟨fun _ => z,⟨rfl,?_⟩,?_⟩
    · intro s
      simpa [Hamilton,hz] using! (hasDerivAt_const s z)
    · intro u hu
      have hd (s : ℝ) : HasDerivAt u 0 s := by
        have he := P1S4Energy.conserve ha hp hu s
        rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at he
        have hs := (div_eq_zero_iff.mp he).resolve_right (hp _).ne'
        have h0 : (u s).2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
        simpa [Hamilton,h0] using! hu.2 s
      funext t
      have he := is_const_of_deriv_eq_zero (f:=u) (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t 0
      exact he.trans hu.1
  exact h z (div_pos (pow_pos (norm_pos_iff.mpr hz) 2) (hp _))

theorem reverse {z : Pair} {u : ℝ → Pair} (hu : Trajectory a z u) :
    Trajectory a (flip z) (fun t => flip (u (-t))) := by
  refine ⟨by simp [hu.1],?_⟩
  intro s
  obtain ⟨hx,hv⟩ := P1S4Energy.components hu (-s)
  have dx := hx.scomp s (hasDerivAt_id' s).neg
  have dv := (hv.scomp s (hasDerivAt_id' s).neg).neg
  simpa only [P1Path.flip,Hamilton,Function.comp_def,Pi.neg_apply,neg_smul,one_smul,
    neg_neg,norm_neg,smul_neg] using! dx.prodMk dv

theorem shift {z : Pair} {u : ℝ → Pair} (hu : Trajectory a z u) (r : ℝ) :
    Trajectory a (u r) (fun t => u (t+r)) := by
  refine ⟨by simp,?_⟩
  intro s
  simpa only [Function.comp_def,one_smul] using!
    (hu.2 (s+r)).scomp s ((hasDerivAt_id' s).add_const r)

theorem build (ha : ContDiff ℝ 1 a) {c D : ℝ} (hc : 0 < c)
    (hl : ∀ x, c ≤ a x) (hh : ∀ x, a x ≤ D) (hu : Complete a) :
    ∃ Φ : Flow, (∀ z, Trajectory a z (fun t => Φ t z)) ∧
      Continuous (Function.uncurry Φ) ∧
      (∀ s r x, Φ s (Φ r x) = Φ (s+r) x) ∧
      (∀ s x, Φ s (flip x) = flip (Φ (-s) x)) ∧
      (∀ z : Pair, z.2 ≠ 0 → ∃ E : ℝ, 0 < E ∧ ∀ s, ‖(Φ s z).2‖^2 / a (Φ s z).1 = E) := by
  choose u h using fun z => (hu z).exists
  let Φ : Flow := fun t z => u z t
  have hd := ha.differentiable one_ne_zero
  have hp := fun x => hc.trans_le (hl x)
  refine ⟨Φ,h,?_,?_,?_,?_⟩
  · refine P1S4Graph.continuous (P1S4Jet.continuous ha hp) Φ (fun z => (h z).1)
      (fun z => (h z).2) ?_ ?_
    · intro z w hw hw' s
      exact congrFun ((hu z).unique ⟨hw,hw'⟩ (h z)) s
    · intro p T _
      let R := ‖p.2‖+1
      let P := Real.sqrt (R^2/c*D)
      refine ⟨Metric.closedBall (0:Pair) (max (2/c * P * T + R) P),isCompact_closedBall _ _,?_⟩
      have hn : ∀ᶠ q : ℝ × Pair in 𝓝 p, ‖q.2‖ < R :=
        continuous_snd.norm.continuousAt.eventually
          (gt_mem_nhds (show ‖p.2‖ < R by unfold R; linarith))
      filter_upwards [hn] with q hq
      intro s hs
      exact P1S4Energy.compact_control hd hc hl hh hq.le (h q.2) hs
  · intro s r z
    exact congrFun ((hu _).unique (h (u z r)) (shift (h z) r)) s
  · intro s z
    exact congrFun ((hu _).unique (h (flip z)) (reverse (h z))) s
  · intro z hz
    exact ⟨_,div_pos (pow_pos (norm_pos_iff.mpr hz) 2) (hp _),
      P1S4Energy.conserve hd hp (h z)⟩

#print axioms entire
#print axioms reverse
#print axioms shift
#print axioms build
end Helmholtz.P1S4Flow
end
