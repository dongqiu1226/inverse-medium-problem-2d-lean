import Helmholtz.P1S5Prior

/-!
Class C. Lemma 5.5, source/main.tex 1665–1668.
Realize the closure of the fourth-order jets in the compact-open
topology. The uniform support condition will give global convergence.
-/
noncomputable section
namespace Helmholtz.P1S5Prior
open Helmholtz.Data Helmholtz.Interfaces Set Filter
open scoped Topology
set_option maxHeartbeats 1300000

abbrev Section := C(Plane,Jet)
def family (S : Set Medium) : Set Section :=
  {g | ∃ n ∈ S, (g : Plane → Jet) = jet n.n}

theorem jet_continuous {f : Plane → ℝ} (hf : ContDiff ℝ 4 f) :
    Continuous (jet f) := by
  have hd : ContDiff ℝ (4:ℕ) f := by simpa using hf
  exact continuous_pi fun i => (contDiff_nat_iff_continuous_differentiable.mp hd).1
    i.val (by omega)

theorem compact_container {B : ℝ} (hb : 1 ≤ B) :
    IsCompact {g : Section | (∀ x, ‖g x‖ ≤ B) ∧
      ∀ x y, dist (g x) (g y) ≤ B * dist x y} := by
  letI := proper_jet
  let R := {f : Plane → Jet | ∀ x y, dist (f x) (f y) ≤ B * dist x y}
  let S := Set.pi univ (fun _ : Plane => Metric.closedBall (0:Jet) B) ∩ R
  have hr : IsClosed R := by
    unfold R
    simp only [ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ?_ continuous_const
    fun_prop
  have hs : IsCompact S := (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)).inter_right hr
  have hw : Tendsto (fun t : ℝ => B*t) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_const.mul continuous_id : Continuous (fun t : ℝ => B*t)).tendsto 0
  have hc {g : Plane → Jet} (h : g ∈ R) : Continuous g :=
    (Metric.equicontinuous_of_continuity_modulus _ hw (fun _ : Unit => g)
      (fun x y _ => h x y)).continuous ()
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have he : ContinuousMap.toFun '' {g : Section | (∀ x, ‖g x‖ ≤ B) ∧
        ∀ x y, dist (g x) (g y) ≤ B * dist x y} = S := by
      ext f
      constructor
      · rintro ⟨g,⟨h,h'⟩,rfl⟩
        refine ⟨?_,h'⟩
        intro x _
        change g x ∈ Metric.closedBall (0:Jet) B
        rw [Metric.mem_closedBall,dist_zero_right]
        exact h x
      intro h
      refine ⟨⟨f,hc h.2⟩,⟨?_,h.2⟩,rfl⟩
      intro x
      have hh : f x ∈ Metric.closedBall (0:Jet) B := h.1 x (mem_univ _)
      rwa [Metric.mem_closedBall,dist_zero_right] at hh
    rwa [he]
  exact Metric.equicontinuous_of_continuity_modulus _ hw _ (fun x y i => i.2.2 x y)

theorem compact_family {S : Set Medium} (hs : SimpleFamily S) :
    IsCompact (closure (family S)) := by
  obtain ⟨B,hB,hS⟩ := uniform_fourth hs
  have hk := compact_container hB
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  rintro g ⟨n,hn,he⟩
  obtain ⟨_,hb,hd⟩ := hS n hn
  constructor
  · intro x
    rw [he]
    exact (pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)).mpr
      (fun i => hb i.val (by omega) x)
  intro x y
  rw [he,dist_eq_norm,dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hB) (norm_nonneg _))).mpr
    (fun i => hd i.val (by omega) x y)

#print axioms jet_continuous
#print axioms compact_container
#print axioms compact_family
end Helmholtz.P1S5Prior
end
