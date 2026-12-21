import EscapeGraph

/-!
Lemmas 4.8–4.9. Class C. Build a strictly ordered part of a
complex L² operator by a finite family of actual measurable masks.
The error is counted only once per occupied bin of the input weight.
This is an additional route into the existing finite_iteration proof.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph
open Set MeasureTheory Helmholtz2D.FiniteIteration

abbrev AddOp := Signal →+ Signal

def mask (S : Set Plane) (hs : MeasurableSet S) (f : Signal) : Signal :=
  (MemLp.indicator hs (Lp.memLp f)).toLp (S.indicator (fun x => f x))

theorem mask_ae (S : Set Plane) (hs : MeasurableSet S) (f : Signal) :
    ∀ᵐ x ∂(volume : Measure Plane), mask S hs f x = S.indicator (fun y => f y) x :=
  (MemLp.indicator hs (Lp.memLp f)).coeFn_toLp

def project (S : Set Plane) (hs : MeasurableSet S) : AddOp where
  toFun := mask S hs
  map_zero' := by
    apply Lp.ext
    filter_upwards [mask_ae S hs 0, Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx hz
    change (0 : Signal) x = 0 at hz
    by_cases h : x ∈ S <;> simp [hx, Set.indicator, h, hz]
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [mask_ae S hs (f+g), mask_ae S hs f, mask_ae S hs g,
      Lp.coeFn_add f g, Lp.coeFn_add (mask S hs f) (mask S hs g)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₂, h₃]
    by_cases h : x ∈ S <;> simp only [Set.indicator, h, h₄, Pi.add_apply, if_true, if_false, zero_add]

theorem mask_norm (S : Set Plane) (hs : MeasurableSet S) (f : Signal) :
    ‖mask S hs f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mask_ae S hs f] with x hx
  rw [hx]
  by_cases h : x ∈ S <;> simp [Set.indicator, h]

theorem mask_split (S U : Set Plane) (hs : MeasurableSet S) (hu : MeasurableSet U)
    (f : Signal) :
    mask S hs f = mask (S ∩ U) (hs.inter hu) f + mask (S \ U) (hs.diff hu) f := by
  apply Lp.ext
  filter_upwards [mask_ae S hs f, mask_ae (S ∩ U) (hs.inter hu) f,
    mask_ae (S \ U) (hs.diff hu) f,
    Lp.coeFn_add (mask (S ∩ U) (hs.inter hu) f) (mask (S \ U) (hs.diff hu) f)]
    with x hx hi hd ha
  rw [hx, ha, Pi.add_apply, hi, hd]
  by_cases h : x ∈ S <;> by_cases k : x ∈ U <;> simp [Set.indicator, h, k]

theorem mask_complement (X : Set Plane) (hx : MeasurableSet X) (f : Signal) :
    f - mask X hx f = mask Xᶜ hx.compl f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub f (mask X hx f), mask_ae X hx f,
    mask_ae Xᶜ hx.compl f] with x hs h₁ h₂
  rw [hs, Pi.sub_apply, h₁, h₂]
  by_cases h : x ∈ X <;> simp [Set.indicator, h]

theorem mask_all (f : Signal) : mask univ MeasurableSet.univ f = f := by
  apply Lp.ext
  filter_upwards [mask_ae univ MeasurableSet.univ f] with x hx
  simpa using hx

theorem mask_empty {S : Set Plane} (hs : MeasurableSet S)
    (he : ∀ x, x ∉ S) (f : Signal) : mask S hs f = 0 := by
  apply Lp.ext
  filter_upwards [mask_ae S hs f, Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx hz
  exact (hx.trans (Set.indicator_of_notMem (he x) _)).trans hz.symm

/-- A single rectangle shifts every level. The masks are applied on the
whole L² space, without a measure-zero assumption on the level surfaces. -/
theorem mask_shift {v : Plane → ℝ} {γ l : ℝ}
    {S X : Set Plane} (hs : MeasurableSet S) (hx : MeasurableSet X)
    (hin : ∀ y ∈ S, l < v y) (hout : ∀ x ∈ X, v x ≤ l-γ)
    (A : AddOp) (t : ℝ) (f : Signal) (hf : f ∈ level v t) :
    mask X hx (A (mask S hs f)) ∈ level v (t-γ) := by
  rcases le_total t l with ht | ht
  · have hzero : mask S hs f = 0 := by
      change ∀ᵐ y ∂(volume : Measure Plane), t < v y → f y = 0 at hf
      apply Lp.ext
      filter_upwards [mask_ae S hs f, hf, Lp.coeFn_zero ℂ 2 (volume : Measure Plane)]
        with y hy hf' hz
      rw [hy, hz]
      change S.indicator (fun x => f x) y = 0
      by_cases h : y ∈ S
      · rw [Set.indicator_of_mem h]
        exact hf' (ht.trans_lt (hin y h))
      · exact Set.indicator_of_notMem h _
    rw [hzero, map_zero]
    change project X hx 0 ∈ level v (t-γ)
    rw [map_zero]
    exact (level v _).zero_mem
  · let g := A (mask S hs f)
    change ∀ᵐ x ∂(volume : Measure Plane), t-γ < v x → mask X hx g x = 0
    filter_upwards [mask_ae X hx g] with x h
    intro hgt
    have hnot : x ∉ X := fun hmem =>
      (not_le_of_gt hgt) ((hout x hmem).trans (sub_le_sub_right ht γ))
    exact h.trans (Set.indicator_of_notMem hnot _)

def SmallRectangles (v : Plane → ℝ) (γ : ℝ) (A : AddOp) (ε : ℝ) : Prop :=
  ∀ X Y : Set Plane, ∀ hx : MeasurableSet X, ∀ hy : MeasurableSet Y,
    (∀ x ∈ X, ∀ y ∈ Y, v y < v x + 2*γ) →
      ∀ f : Signal, ‖mask X hx (A (mask Y hy f))‖ ≤ ε * ‖f‖

theorem bins (a b : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ s : Finset ℝ, Icc a b ⊆ ⋃ l ∈ s, Ioo l (l+γ) := by
  have hc : Icc a b ⊆ ⋃ l : ℝ, Ioo l (l+γ) := by
    intro x _
    exact mem_iUnion.mpr ⟨x-γ/2,by constructor <;> linarith⟩
  exact isCompact_Icc.elim_finite_subcover (fun l => Ioo l (l+γ))
    (fun _ => isOpen_Ioo) hc


/-- Choose the ordered operator before the error size. Overlapping
input bins are made disjoint by subtracting all earlier bins. -/
theorem ordered_mask {v : Plane → ℝ} (hv : Measurable v) (γ : ℝ)
    (A : AddOp) (s : Finset ℝ) (S : Set Plane) (hs : MeasurableSet S)
    (cov : ∀ y ∈ S, v y ∈ ⋃ l ∈ s, Ioo l (l+γ)) :
    ∃ T : AddOp,
      (∀ t f, f ∈ level v t → T f ∈ level v (t-γ)) ∧
      ∀ ε : ℝ, SmallRectangles v γ A ε → ∀ f : Signal,
        ‖A (mask S hs f) - T f‖ ≤ (s.card : ℝ)*ε*‖f‖ := by
  classical
  induction s using Finset.induction_on generalizing S with
  | empty =>
    have hno (x : Plane) : x ∉ S := by
      intro hx
      simpa using cov x hx
    refine ⟨0, fun t _ _ => (level v (t-γ)).zero_mem, ?_⟩
    intro ε _ f
    simp [mask_empty hs hno f]
  | insert l s hls ih =>
    let U := v ⁻¹' Ioo l (l+γ)
    let X := v ⁻¹' Iic (l-γ)
    have hu : MeasurableSet U := hv measurableSet_Ioo
    have hx : MeasurableSet X := hv measurableSet_Iic
    have hcov : ∀ y ∈ S \ U, v y ∈ ⋃ u ∈ s, Ioo u (u+γ) := by
      intro y hy
      obtain ⟨u,hu'⟩ := mem_iUnion.mp (cov y hy.1)
      obtain ⟨hus,hyu⟩ := mem_iUnion.mp hu'
      rcases Finset.mem_insert.mp hus with rfl | h
      · exact (hy.2 hyu).elim
      · exact mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨h,hyu⟩⟩
    obtain ⟨T,ht,herr⟩ := ih (S \ U) (hs.diff hu) hcov
    let P := (project X hx).comp (A.comp (project (S ∩ U) (hs.inter hu)))
    refine ⟨P+T,?_,?_⟩
    · intro t f hf
      exact (level v (t-γ)).add_mem
        (mask_shift (l := l) (hs.inter hu) hx
          (fun y hy => hy.2.1) (fun x hx' => hx') A t f hf) (ht t f hf)
    · intro ε htest f
      have hsep : ∀ x ∈ Xᶜ, ∀ y ∈ S ∩ U, v y < v x + 2*γ := by
        intro x hxx y hyy
        have h₁ : ¬ v x ≤ l-γ := hxx
        have h₂ : v y < l+γ := hyy.2.2
        linarith
      have hb := htest Xᶜ (S ∩ U) hx.compl (hs.inter hu) hsep f
      have hr := herr ε htest f
      change ‖A (mask S hs f) -
        (mask X hx (A (mask (S ∩ U) (hs.inter hu) f)) + T f)‖ ≤ _
      rw [mask_split S U hs hu f, map_add, add_sub_add_comm, mask_complement]
      refine (norm_add_le _ _).trans ((add_le_add hb hr).trans_eq ?_)
      rw [Finset.card_insert_of_notMem hls, Nat.cast_add, Nat.cast_one]
      ring

theorem ordered_part {a b γ : ℝ} {v : Plane → ℝ}
    (hv : Measurable v) (bounds : ∀ x, v x ∈ Icc a b)
    (s : Finset ℝ) (cov : Icc a b ⊆ ⋃ l ∈ s, Ioo l (l+γ))
    (A : AddOp) :
    ∃ T : AddOp,
      (∀ t f, f ∈ level v t → T f ∈ level v (t-γ)) ∧
      ∀ ε : ℝ, SmallRectangles v γ A ε → ∀ f : Signal,
        ‖A f - T f‖ ≤ (s.card : ℝ)*ε*‖f‖ := by
  obtain ⟨T,ht,he⟩ := ordered_mask hv γ A s univ MeasurableSet.univ
    (fun y _ => cov (bounds y))
  refine ⟨T,ht,?_⟩
  intro ε hh f
  simpa only [mask_all] using he ε hh f

/-- Fixed set of scales, one operator per scale and branch. Reuse the
kernel-verified finite_iteration without modifying any of its modules. -/
theorem fixed_scale_masks {q L : ℕ} (σ : Fin q → ℝ)
    (A : ℝ → Fin q → AddOp) (u g : ℝ → Signal)
    {v : Plane → ℝ} {a b γ B ε : ℝ} (hv : Measurable v)
    (bounds : ∀ x, v x ∈ Icc a b)
    (gap : b-a < (L : ℝ)*γ) (hB : 0 ≤ B) (he : 0 ≤ ε)
    (s : Finset ℝ) (cov : Icc a b ⊆ ⋃ l ∈ s, Ioo l (l+γ))
    (small : (s.card : ℝ)*ε ≤ 1)
    (eqn : ∀ k ∈ scales σ L, u k = g k + ∑ j : Fin q, A k j (u (σ j*k)))
    (bd : ∀ k ∈ scales σ L, ∀ j f, ‖A k j f‖ ≤ B*‖f‖)
    (off : ∀ k ∈ scales σ L, ∀ j, SmallRectangles v γ (A k j) ε) :
    let F := factor ((q:ℝ)*(B+1)) L
    ∃ r ∈ scales σ L, (∀ k ∈ scales σ L, ‖u k‖ ≤ ‖u r‖) ∧
      ‖u 1‖ ≤ F * (∑ k ∈ scales σ L, ‖g k‖) + F*q*((s.card:ℝ)*ε)*‖u r‖ := by
  classical
  choose T hshift herror using fun k j => ordered_part hv bounds s cov (A k j)
  have herr (k : ℝ) (hk : k ∈ scales σ L) (j : Fin q) (f : Signal) :=
    herror k j ε (off k hk j) f
  refine finite_iteration σ T (fun k j => A k j - T k j) u g (level v)
    (add_nonneg hB zero_le_one) (by positivity : 0 ≤ (s.card:ℝ)*ε)
    (level_top fun x => (bounds x).2) (level_bottom fun x => (bounds x).1)
    (fun k _ j => hshift k j) gap ?_ ?_ (fun k hk j f => herr k hk j f)
  · intro k hk
    rw [eqn k hk]
    apply congrArg (g k + ·)
    refine Finset.sum_congr rfl ?_
    intro j _
    change A k j (u (σ j*k)) =
      T k j (u (σ j*k)) + (A k j (u (σ j*k)) - T k j (u (σ j*k)))
    abel
  · intro k hk j f
    have he' := (herr k hk j f).trans (mul_le_of_le_one_left (norm_nonneg _) small)
    calc
      _ = ‖A k j f - (A k j f - T k j f)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans
        ((add_le_add (bd k hk j f) he').trans_eq (by ring))

#print axioms mask_ae
#print axioms mask_norm
#print axioms mask_split
#print axioms mask_complement
#print axioms mask_all
#print axioms mask_empty
#print axioms mask_shift
#print axioms bins
#print axioms ordered_mask
#print axioms ordered_part
#print axioms fixed_scale_masks

end Helmholtz.Nontrapping.EscapeGraph
end
