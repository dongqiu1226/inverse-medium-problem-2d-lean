import WindowFullTime

/-!
Lemma 4.3. Integrated Stone formula including endpoint atoms.
The two genuine orthogonal projections are constructed in the same
spectral representation as the two signed resolvents.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open Set MeasureTheory Filter
open scoped ComplexConjugate Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ}

def spectralIndicator (S : Set Ω) : Ω → ℂ := S.indicator (fun _ => 1)

theorem indicator_action {P : Op} {S : Set Ω}
    (hP : Mult Φ (spectralIndicator S) P) (f : Signal) :
    ∀ᵐ x ∂μ, Φ (P f) x = S.indicator (fun y => Φ f y) x := by
  filter_upwards [hP f] with x hx
  rw [hx]
  by_cases h : x ∈ S <;> simp [spectralIndicator,Set.indicator,h]

theorem projection_from_set (onto : Function.Surjective Φ) {S : Set Ω}
    (hs : MeasurableSet S) :
    ∃ P : Op, ‖P‖ ≤ 1 ∧ Mult Φ (spectralIndicator S) P ∧
      (∀ f : Signal, P (P f) = P f) ∧
      (∀ f g : Signal, inner ℂ (P g) f = inner ℂ g (P f)) := by
  have hm : Measurable (spectralIndicator S) := measurable_const.indicator hs
  have hb (x : Ω) : ‖spectralIndicator S x‖ ≤ 1 := by
    by_cases h : x ∈ S <;> simp [spectralIndicator,Set.indicator,h]
  obtain ⟨P,hp,hP⟩ := spectral_multiplier Φ onto hm zero_le_one hb
  refine ⟨P,hp,hP,?_,?_⟩
  · intro f
    apply Φ.injective
    apply Lp.ext
    filter_upwards [indicator_action hP (P f),indicator_action hP f] with x h1 h2
    by_cases h : x ∈ S <;> simp [h1,h2,Set.indicator,h]
  · intro f g
    rw [← Φ.inner_map_map (P g) f,← Φ.inner_map_map g (P f),L2.inner_def,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [indicator_action hP g,indicator_action hP f] with x hg hf
    by_cases h : x ∈ S <;> simp [hg,hf,Set.indicator,h]

theorem disjoint_action {P Q : Op} {S T : Set Ω}
    (hp : Mult Φ (spectralIndicator S) P) (hq : Mult Φ (spectralIndicator T) Q)
    (hs : Disjoint S T) (f : Signal) :
    P (Q f) = 0 := by
  apply Φ.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [indicator_action hp (Q f),indicator_action hq f,Lp.coeFn_zero ℂ 2 μ]
    with x hx hy hz
  rw [hx,hz]
  by_cases h : x ∈ S
  · have ht : x ∉ T := fun h' => disjoint_left.mp hs h h'
    simp [Set.indicator,h,ht,hy]
  · simp [Set.indicator,h]

def openE (E : Ω → ℝ) (a b : ℝ) := E ⁻¹' Ioo a b
def edgeE (E : Ω → ℝ) (a b : ℝ) := {x | E x = a ∨ E x = b}

theorem window_sum {a b : ℝ} (hab : a < b) {P Q : Op}
    (hp : Mult Φ (spectralIndicator (openE E a b)) P)
    (hq : Mult Φ (spectralIndicator (edgeE E a b)) Q) :
    Mult Φ (fun y => (window a b (E y) : ℂ)) (P + (1/2 : ℂ) • Q) := by
  intro u
  change ∀ᵐ y ∂μ, Φ (P u + (1/2:ℂ) • Q u) y = _
  rw [map_add,map_smul]
  filter_upwards [hp u,hq u,Lp.coeFn_add (Φ (P u)) ((1/2:ℂ) • Φ (Q u)),
    Lp.coeFn_smul (1/2:ℂ) (Φ (Q u))] with x h1 h2 ha hb
  rw [ha,Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul,h1,h2,window_values hab]
  by_cases hx : E x = a ∨ E x = b
  · have ho : x ∉ openE E a b := by
      change ¬ (a < E x ∧ E x < b)
      rcases hx with h | h <;> simp [h]
    have he : x ∈ edgeE E a b := hx
    simp [spectralIndicator,Set.indicator,ho,he,hx]
  · have he : x ∉ edgeE E a b := hx
    by_cases h : a < E x ∧ E x < b
    · have ho : x ∈ openE E a b := h
      simp [spectralIndicator,Set.indicator,ho,he,hx,h]
    · have ho : x ∉ openE E a b := h
      simp [spectralIndicator,Set.indicator,ho,he,hx,h]


theorem full_stone [SFinite μ] (onto : Function.Surjective Φ) (hE : Measurable E)
    {a b : ℝ} (hab : a < b) :
    ∃ (Rp Rm : ℝ → ℝ → Op) (P Q : Op),
      (∀ ε : ℝ, 0 < ε → ∀ k, Mult Φ (symbol E 1 k ε) (Rp ε k)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ k, Mult Φ (symbol E (-1) k ε) (Rm ε k)) ∧
      Mult Φ (spectralIndicator (openE E a b)) P ∧
      Mult Φ (spectralIndicator (edgeE E a b)) Q ∧
      (∀ f, P (P f) = P f ∧ Q (Q f) = Q f ∧ P (Q f) = 0 ∧ Q (P f) = 0) ∧
      (∀ f g, inner ℂ (P g) f = inner ℂ g (P f) ∧ inner ℂ (Q g) f = inner ℂ g (Q f)) ∧
      ∀ f g : Signal,
      Tendsto (fun ε => ∫ k in Ioc a b,
        inner ℂ g (jump (Rp ε k) (Rm ε k) f)) (𝓝[>] 0)
        (𝓝 (inner ℂ g (P f + (1/2 : ℂ) • Q f))) := by
  have h₁ : MeasurableSet (openE E a b) := hE measurableSet_Ioo
  have h₂ : MeasurableSet (edgeE E a b) :=
    (hE (measurableSet_singleton a)).union (hE (measurableSet_singleton b))
  have hdis : Disjoint (openE E a b) (edgeE E a b) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    change a < E x ∧ E x < b at hx
    rcases hy with h | h
    · exact hx.1.ne' h
    · exact hx.2.ne h
  obtain ⟨Rp,hp⟩ := spectral_resolvents onto hE (σ := 1) (by norm_num)
  obtain ⟨Rm,hm⟩ := spectral_resolvents onto hE (σ := -1) (by norm_num)
  obtain ⟨P,_,hP,hPP,hPa⟩ := projection_from_set onto h₁
  obtain ⟨Q,_,hQ,hQQ,hQa⟩ := projection_from_set onto h₂
  refine ⟨Rp,Rm,P,Q,hp,hm,hP,hQ,
    fun f => ⟨hPP f,hQQ f,disjoint_action hP hQ hdis f,disjoint_action hQ hP hdis.symm f⟩,
    fun f g => ⟨hPa f g,hQa f g⟩,?_⟩
  intro f g
  have hpair : inner ℂ g (P f + (1/2 : ℂ) • Q f) =
      ∫ x, (window a b (E x) : ℂ) * pairDensity Φ f g x ∂μ := by
    let A := P + (1/2:ℂ) • Q
    change inner ℂ g (A f) = _
    rw [← Φ.inner_map_map g (A f),L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [window_sum hab hP hQ f] with x hx
    change Φ (A f) x * conj (Φ g x) = _
    change Φ (A f) x = _ at hx
    rw [hx,pairDensity,mul_assoc]
  rw [hpair]
  exact stone_limit hE hab Rp Rm hp hm f g

#print axioms indicator_action
#print axioms projection_from_set
#print axioms disjoint_action
#print axioms window_sum
#print axioms full_stone

end Helmholtz.Nontrapping.WindowCommutators.Stone
end
