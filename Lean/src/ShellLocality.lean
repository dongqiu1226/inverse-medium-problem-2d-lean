import ShellMultipliers

/-!
Lemma 4.8 and Proposition 4.1. Preservation of the graph estimate
when an annular Fourier cutoff acts on the input. The proof uses
measurable masks in L² and allows distribution kernels.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open MeasureTheory Set Metric

variable {ι : Type*} [PseudoMetricSpace ι] {q : ℕ}

def OffDiagonal (D : Fin q → ℝ → L2Op) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, 0 < M → ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    ∀ h : ℝ, 0 < h → h < d → ∀ j,
    ∀ X Y : Set Plane, ∀ hx : MeasurableSet X, ∀ hy : MeasurableSet Y,
      (∀ x ∈ X, ∀ y ∈ Y, δ ≤ dist x y) → ∀ f : Signal,
      ‖mask X hx (D j h (mask Y hy f))‖ ≤ c*h^M*‖f‖

/-- One mask simultaneously separates the long branch from the graph
and the cutoff from the spatial diagonal. -/
theorem split_rectangle {G : Set (Triple ι)} {δ : ℝ} {i : ι} {X Y : Set Plane}
    (hs : Separated G δ i X Y) :
    ∃ Z : Set Plane, MeasurableSet Z ∧ Separated G (δ/2) i X Z ∧
      ∀ z ∈ Zᶜ, ∀ y ∈ Y, δ/2 ≤ dist z y := by
  let Z := ⋃ y ∈ Y, ball y (δ/2)
  have ho : IsOpen Z := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  refine ⟨Z,ho.measurableSet,?_,?_⟩
  · intro x hx z hz p hp
    obtain ⟨y,hy⟩ := mem_iUnion.mp hz
    obtain ⟨hy',hz'⟩ := mem_iUnion.mp hy
    have hd : dist (i,x,y) (i,x,z) < δ/2 := by
      have hb := mem_ball.mp hz'
      have hyz : 0 ≤ dist y z := dist_nonneg
      rw [Prod.dist_eq,Prod.dist_eq,dist_self,dist_self,max_eq_right hyz,max_eq_right hyz,
        dist_comm y z]
      exact hb
    linarith only [hd,hs x hx y hy' p hp,dist_triangle (i,x,y) (i,x,z) p]
  · intro z hz y hy
    exact le_of_not_gt fun h => hz (mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hy,mem_ball.mpr h⟩⟩)

/-- Quantitative gluing. Only one factor pays the smallness at a
time, so both factors retain their original uniform operator bounds. -/
theorem masked_comp {X Y Z : Set Plane}
    (hx : MeasurableSet X) (hy : MeasurableSet Y) (hz : MeasurableSet Z)
    (L D : L2Op) {B K ε η : ℝ}
    (hb : 0 ≤ B) (he : 0 ≤ ε)
    (hl : ‖L‖ ≤ B) (hd : ‖D‖ ≤ K)
    (h1 : ∀ f : Signal, ‖mask X hx (L (mask Z hz f))‖ ≤ ε*‖f‖)
    (h2 : ∀ f : Signal, ‖mask Zᶜ hz.compl (D (mask Y hy f))‖ ≤ η*‖f‖)
    (f : Signal) :
    ‖mask X hx ((L.comp D) (mask Y hy f))‖ ≤ (ε*K+B*η)*‖f‖ := by
  let u := D (mask Y hy f)
  have hu : ‖u‖ ≤ K*‖f‖ :=
    (D.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (mask_norm Y hy f)
      (norm_nonneg D)).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
  have hs : u = mask Z hz u + mask Zᶜ hz.compl u := by
    rw [← mask_complement Z hz u]; abel
  have hmain := (h1 u).trans (mul_le_mul_of_nonneg_left hu he)
  have herr : ‖mask X hx (L (mask Zᶜ hz.compl u))‖ ≤ B*(η*‖f‖) :=
    (mask_norm _ _ _).trans ((L.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (h2 f) hb)))
  change ‖project X hx (L u)‖ ≤ _
  rw [hs,map_add,map_add]
  exact (norm_add_le _ _).trans ((add_le_add hmain herr).trans_eq (by ring))


theorem cutoff_indexed {I : Type*} {κ : Type*} [PseudoMetricSpace κ] (code : I → κ)
    (G : Set (Triple κ)) (L : I → ℝ → L2Op) (D : Fin q → ℝ → L2Op)
    {d B K : ℝ} (hd : 0 < d) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hl : ∀ i h, 0 < h → h < d → ‖L i h‖ ≤ B)
    (hD : ∀ j h, ‖D j h‖ ≤ K)
    (hoff : IndexedOffGraph (q := q) code G (fun i h _ => L i h)) (hc : OffDiagonal D) :
    IndexedOffGraph code G (fun i h j => (L i h).comp (D j h)) := by
  intro δ hδ M hM
  obtain ⟨c,d₁,hc₁,hd₁,h1⟩ := hoff (δ/2) (by positivity) M hM
  obtain ⟨r,d₂,hc₂,hd₂,h2⟩ := hc (δ/2) (by positivity) M hM
  refine ⟨c*K+B*r+1,min d (min d₁ d₂),by positivity,by positivity,?_⟩
  intro i h hh hs j X Y hx hy sep f
  obtain ⟨hd',hs'⟩ := lt_min_iff.mp hs
  obtain ⟨ht,ht'⟩ := lt_min_iff.mp hs'
  obtain ⟨Z,hz,sg,sd⟩ := split_rectangle sep
  have hbound := masked_comp hx hy hz (L i h) (D j h) hb
    (by positivity : 0 ≤ c*h^M) (hl i h hh hd') (hD j h)
    (h1 i h hh ht j X Z hx hz sg) (h2 h hh ht' j Zᶜ Y hz.compl hy sd) f
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ = (c*K+B*r)*h^M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem cutoff_graph (G : Set (Triple ι)) (L : ι → ℝ → L2Op) (D : Fin q → ℝ → L2Op)
    {d B K : ℝ} (hd : 0 < d) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hl : ∀ i h, 0 < h → h < d → ‖L i h‖ ≤ B)
    (hD : ∀ j h, ‖D j h‖ ≤ K)
    (hoff : OffGraph (q := q) G (fun i h _ => L i h)) (hc : OffDiagonal D) :
    OffGraph G (fun i h j => (L i h).comp (D j h)) := by
  exact cutoff_indexed id G L D hd hb hk hl hD hoff hc

#print axioms split_rectangle
#print axioms masked_comp
#print axioms cutoff_indexed
#print axioms cutoff_graph

end Helmholtz.Nontrapping.EscapeGraph
end
