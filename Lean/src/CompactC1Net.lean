import ApproximateFamily

/-!
Lemma 2.1. An intrinsic finite net for the uniformly C¹ topology.
The parameters are functions on the whole plane. This argument uses
the compactness notion of the Hamilton flow files directly, so no
bounded-function-space metric needs to be chosen on all coefficients.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

variable {m n u : Fn} {a b d : ℝ} {A : Set Fn}

theorem close_weaken (h : C1Close m n a) (hd : a ≤ d) : C1Close m n d :=
  fun x => ⟨(h x).1.trans hd,(h x).2.trans hd⟩

theorem close_add (h : C1Close m n a) (k : C1Close n u b) (hd : a+b ≤ d) :
    C1Close m u d := by
  intro x
  have h₁ : |m x-u x| ≤ a+b := by
    rw [show m x-u x = (m x-n x)+(n x-u x) by ring]
    exact (abs_add_le _ _).trans (add_le_add (h x).1 (k x).1)
  have h₂ : ‖fderiv ℝ m x-fderiv ℝ u x‖ ≤ a+b := by
    rw [show fderiv ℝ m x-fderiv ℝ u x =
          (fderiv ℝ m x-fderiv ℝ n x)+(fderiv ℝ n x-fderiv ℝ u x) by abel]
    exact (norm_add_le _ _).trans (add_le_add (h x).2 (k x).2)
  exact ⟨h₁.trans hd,h₂.trans hd⟩

/-- The selected centers belong to A. The radius is chosen before
the centers and applies simultaneously to the function and its gradient. -/
theorem c1_net (ha : compactC1 A) (hd : 0 < d) :
    ∃ J : Finset A, ∀ m : A, ∃ n ∈ J, C1Close m.val n.val d := by
  classical
  by_contra bad
  push_neg at bad
  choose chooseNext hnext using bad
  let J : ℕ → Finset A := Nat.rec ∅ (fun _ s => insert (chooseNext s) s)
  let x := fun j => chooseNext (J j)
  have step (j) : J (j+1) = insert (x j) (J j) := rfl
  have mono : Monotone J := by
    apply monotone_nat_of_le_succ
    intro j
    rw [step j]
    exact Finset.subset_insert _ _
  have hx {i j : ℕ} (h : i < j) : x i ∈ J j := by
    have he : x i ∈ J (i+1) := by rw [step]; exact Finset.mem_insert_self _ _
    exact mono (Nat.succ_le_of_lt h) he
  obtain ⟨m,_,σ,hσ,hlim⟩ := ha (fun i => (x i).val) (fun i => (x i).property)
  obtain ⟨i,hi⟩ := eventually_atTop.1 (hlim (d/2) (half_pos hd))
  have hnear : C1Close (x (σ (i+1))).val (x (σ i)).val d :=
    close_add (hi (i+1) (Nat.le_succ _)) (close_swap (hi i le_rfl) le_rfl) (by linarith)
  exact hnext (J (σ (i+1))) (x (σ i)) (hx (hσ (Nat.lt_succ_self _))) hnear

/-- A non-metric-space version of the uniform neighborhood lemma.
A predicate is allowed to depend on a witness w which must remain
fixed for every coefficient in the selected neighborhood. -/
theorem uniform_neighborhood {W : Type*} {P : W → Fn → ℝ → Prop}
    (ha : compactC1 A)
    (weaken : ∀ w n r d, P w n r → 0 < d → d ≤ r → P w n d)
    (point : ∀ m ∈ A, ∃ (w : W) (r : ℝ), 0 < r ∧
      ∀ n ∈ A, C1Close n m r → P w n r) :
    ∃ d : ℝ, 0 < d ∧ ∀ m ∈ A, ∃ w : W, ∀ n ∈ A, C1Close n m d → P w n d := by
  classical
  by_contra bad
  push_neg at bad
  choose x hx fail using fun j => bad (accuracy j) (accuracy_pos j)
  obtain ⟨m,hm,σ,hσ,hlim⟩ := ha x hx
  obtain ⟨w,r,hr,hw⟩ := point m hm
  have ht := (accuracy_zero.comp hσ.tendsto_atTop).eventually (Iio_mem_nhds (half_pos hr))
  obtain ⟨j,hj,hj'⟩ := (ht.and (hlim (r/2) (half_pos hr))).exists
  have hsmall : accuracy (σ j) < r/2 := hj
  obtain ⟨n,hn,hc,hbad⟩ := fail (σ j) w
  have hnear : C1Close n m r := close_add hc hj' (by linarith)
  exact hbad (weaken w n r _ (hw n hn hnear) (accuracy_pos _) (by linarith))

/-- The proof needs no choice of a coefficient outside A, even for
an empty set of coefficients. -/
theorem finite_witnesses {W : Type*} {P : W → Fn → ℝ → Prop}
    (ha : compactC1 A)
    (weaken : ∀ w n r d, P w n r → 0 < d → d ≤ r → P w n d)
    (point : ∀ m ∈ A, ∃ (w : W) (r : ℝ), 0 < r ∧
      ∀ n ∈ A, C1Close n m r → P w n r) :
    ∃ (d : ℝ) (J : Finset W), 0 < d ∧ (∀ m ∈ A, ∃ w ∈ J, P w m d) ∧
      ∀ w ∈ J, ∃ m ∈ A, P w m d := by
  classical
  obtain ⟨d,hd,chooseW⟩ := uniform_neighborhood ha weaken point
  choose w hw using fun m : A => chooseW m.val m.property
  obtain ⟨K,hK⟩ := c1_net ha hd
  refine ⟨d,K.image w,hd,?_,?_⟩
  · intro n hn
    obtain ⟨m,hm,hc⟩ := hK ⟨n,hn⟩
    exact ⟨w m,Finset.mem_image_of_mem _ hm,hw m n hn hc⟩
  · intro v hv
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨m.val,m.property,hw m _ m.property (close_self _ hd)⟩

#print axioms close_weaken
#print axioms close_add
#print axioms c1_net
#print axioms uniform_neighborhood
#print axioms finite_witnesses

end Helmholtz.Concentration.Shortening.Rounding
end
