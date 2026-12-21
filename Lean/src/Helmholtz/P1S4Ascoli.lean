import Helmholtz.Interfaces

/-! Lemma 4.2, lines 845–846, C. A compact-open version of
Arzelà–Ascoli on the entire physical plane. The output is convergence
on every compact set along a single subsequence. -/
noncomputable section
open Set Filter Helmholtz.Data
open scoped Topology
namespace Helmholtz.P1S4Ascoli

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

theorem family (F : ℕ → Plane → E) (B : ℝ) (ω : ℝ → ℝ)
    (hw : Tendsto ω (𝓝 0) (𝓝 0))
    (hb : ∀ n x, ‖F n x‖ ≤ B) (hm : ∀ n x y, dist (F n x) (F n y) ≤ ω (dist x y)) :
    ∃ g : Plane → E, Continuous g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (F ∘ φ) g atTop K := by
  let R := {f : Plane → E | ∀ x y, dist (f x) (f y) ≤ ω (dist x y)}
  let S := Set.pi univ (fun _ : Plane => Metric.closedBall (0:E) B) ∩ R
  have hr : IsClosed R := by
    unfold R
    simp only [ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ?_ continuous_const
    fun_prop
  have hs : IsCompact S := (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)).inter_right hr
  have hcont {g : Plane → E} (h : g ∈ R) : Continuous g :=
    (Metric.equicontinuous_of_continuity_modulus ω hw (fun _ : Unit => g)
      (fun x y _ => h x y)).continuous ()
  let K := {f : C(Plane,E) | (f : Plane → E) ∈ S}
  have him : ContinuousMap.toFun '' K = S := by
    ext g
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact hf
    · intro hg
      exact ⟨⟨g,hcont hg.2⟩,hg,rfl⟩
  have hk : IsCompact K := by
    apply ArzelaAscoli.isCompact_of_equicontinuous
    · rwa [him]
    exact Metric.equicontinuous_of_continuity_modulus ω hw _ (fun x y i => i.2.2 x y)
  let f : ℕ → C(Plane,E) := fun n => ⟨F n,hcont (hm n)⟩
  have hf (n) : f n ∈ K := by
    refine ⟨?_,hm n⟩
    intro x _
    change F n x ∈ Metric.closedBall (0:E) B
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb n x
  obtain ⟨g,_,φ,hφ,hg⟩ := hk.tendsto_subseq hf
  exact ⟨g,g.continuous,φ,hφ,ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hg⟩

#print axioms family
end Helmholtz.P1S4Ascoli
end
