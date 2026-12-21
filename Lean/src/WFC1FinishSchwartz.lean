import RealGenerator

/-! Relate the Schwartz pairing on the plane to the complex inner
product on the disk. In the product formula both full operators must
act before restriction. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff SchwartzMap
namespace Helmholtz.Instability.P1HS.Cone.SchwartzDisk
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace

abbrev Wave := 𝓢(ℂ,ℂ)
abbrev Action := ℝ → Slice ℂ → Wave → Wave

def asTest (f : CompactTest) : Wave :=
  let hc : HasCompactSupport f.val := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 4)
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hz (f.property.2 z h)
  hc.toSchwartzMap f.property.1

def representative (g : Wave) : SmoothPlane := ⟨⟨g,g.continuous⟩,g.smooth'⟩

def cut (g : Wave) := projectSmooth (representative g)

def pair (f g : Wave) : ℂ := ∫ z, conj (f z) * g z

theorem cut_ae (g : Wave) :
    ∀ᵐ x ∂area, cut g x = g (coordinates x) :=
  embed_ae area ((representative g).val.comp coordinates)

theorem pairing (f : CompactTest) (g : Wave) :
    inner ℂ (insertTest f) (cut g) = pair (asTest f) g := by
  let v := fun z => conj (f.val z) * g z
  have hz : ∀ z ∉ Metric.closedBall (0:ℂ) 4, v z = 0 := by
    intro z hz
    have h : 4 < ‖z‖ := by simpa [Metric.mem_closedBall] using hz
    simp [v,f.property.2 z h]
  change inner ℂ (insertTest f) (cut g) = ∫ z, v z
  rw [L2.inner_def,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← coord_area,coord_embed.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards [embed_ae area (f.val.comp coordinates),cut_ae g] with x hx hg
  rw [insertTest,hx,hg]
  simp [v,RCLike.inner_apply,mul_comm]

theorem pairing_left (f : Wave) (g : CompactTest) :
    inner ℂ (cut f) (insertTest g) = pair f (asTest g) := by
  rw [← inner_conj_symm,pairing,pair,pair,← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by simp [mul_comm]

def Class (w : ℂ × ℂ → ℝ) (a : Slice ℂ) := SymbolSequence w (fun _ => a)

theorem monotone_class {w u : ℂ × ℂ → ℝ} (hn : ∀ x, 0 ≤ w x) (hu : ∀ x, w x ≤ u x)
    {a : Slice ℂ} (ha : Class w a) : Class u a := by
  refine ⟨ha.1,?_⟩
  intro n
  obtain ⟨C,hC⟩ := ha.2 n
  refine ⟨|C|,?_⟩
  intro i x
  exact (hC i x).trans (mul_le_mul (le_abs_self _) (hu x) (hn x) (abs_nonneg _))

theorem order_zero {a : Slice ℂ} (ha : Class orderMinusTwo a) : Class (fun _ => 1) a := by
  have h (x : ℂ × ℂ) : 1 ≤ orderTwo x := le_add_of_nonneg_right (sq_nonneg _)
  exact monotone_class (fun x => inv_nonneg.mpr (zero_le_one.trans (h x)))
    (fun x => inv_le_one_of_one_le₀ (h x)) ha

theorem order_two {a : Slice ℂ} (ha : Class (fun _ => 1) a) : Class orderTwo a :=
  monotone_class (fun _ => zero_le_one) (fun _ => le_add_of_nonneg_right (sq_nonneg _)) ha

theorem kinetic_class : Class orderTwo kineticSymbol := by
  have h : Weighted (fun y : Phase ℂ => orderTwo (project y))
      (fun _ y => square y + (-1:ℝ)) :=
    (kinetic_order (E:=ℂ)).add
      ((Weighted.trivial_iff.mpr (P1Flow.Moderate.constant (-1:ℝ))).grow W_one)
  have hh := normalize_symbol (w:=orderTwo) (N:=fun _ => 1) (b:=fun _ => 0) h 0
    (fun _ => le_rfl) (fun _ => by norm_num)
  simp only [one_pow,inv_one,one_smul] at hh
  have he : (fun _ : ℕ => kineticSymbol) =
      fun _ : ℕ => frozenJet (fun (_ : ℝ) (y : Phase ℂ) => square y + (-1:ℝ)) 0 1 0 := by
    funext i x
    exact sub_eq_add_neg _ _
  unfold Class
  rw [he]
  exact hh

#print axioms pairing
#print axioms kinetic_class
end Helmholtz.Instability.P1HS.Cone.SchwartzDisk
end
