import NextA1FlatDisk

/-! Apply the unscaled Poisson estimate once on a slightly larger
disk. Interpolate each first derivative on an interior cutoff. This
is where h, rather than h², is recovered on the gradient. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc.Flat
open Set Filter MeasureTheory
open scoped Real ContDiff Topology
open Helmholtz.Direct.Comparison
open Helmholtz.Paper.SmoothRows

variable {r R h C B M : ℝ} {u v w : Signal} {i : Fin 2}

theorem gradient (b : Bump r R C) (hc : 0 ≤ C) (hh : 0 < h) (hs : h ≤ 1)
    (hu : ‖u‖ ≤ B) (hv : h^2 * ‖v‖ ≤ M) (hw : h^2 * ‖w‖ ≤ M)
    (hx : WeakPartial R i u v) (hy : WeakPartial R i v w) :
    h*‖trim r v‖ ≤ C*(2*B+3*M) := by
  obtain ⟨F,hF,hf⟩ := multiply b.test b.base u
  obtain ⟨D,G,hd,hg⟩ := b.component hF hx hy
  have h₀ : h^2*‖u‖ ≤ B :=
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.le hs)).trans hu
  refine (mul_le_mul_of_nonneg_left (trim_bound hd.same) hh.le).trans
    ((hd.interpolate hh).trans ((add_le_add hf (mul_le_mul_of_nonneg_left hg
      (sq_nonneg h))).trans ?_))
  calc
    _ = C*(‖u‖+h^2*‖u‖+2*(h^2*‖v‖)+h^2*‖w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hu,h₀,hv,hw]) hc

theorem scale_graph {A : ℝ} (ha : 0 < A) (hh : 0 < h) (hs : h ≤ 1) (u v : Signal) :
    h^2*(A*(‖u‖+‖(((h:ℂ)^2)⁻¹) • v‖)) ≤ A*(‖u‖+‖v‖) := by
  rw [norm_smul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hh.le]
  calc
    _ = A*(h^2*‖u‖+‖v‖) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.le hs)) le_rfl) ha.le

set_option maxHeartbeats 800000 in
theorem interior (p : PoissonInteriorL2) : ∃ A : ℝ, 0 ≤ A ∧ flatInterior 3 A := by
  obtain ⟨A,hA,hp⟩ := p (7/2) (3+1) (by norm_num) (by norm_num)
  obtain ⟨C,hC,⟨b⟩⟩ := bump (r:=3) (R:=7/2) (by norm_num) (by norm_num)
  have hc := zero_le_one.trans hC
  refine ⟨1+2*C*(2+3*A)+4*A,by positivity,?_⟩
  intro h hh hs f g u v _ _ hu hv hgraph
  obtain ⟨D,Q,hq⟩ := (hp _ _ (graph_unit hh hu hv hgraph)).zero_extension
  let B := ‖u‖+‖v‖
  obtain ⟨h₁,h₂⟩ := hq.coordinate
  have hd (i) : h^2*‖D i‖ ≤ A*B :=
    (mul_le_mul_of_nonneg_left (h₁ i) (sq_nonneg _)).trans (scale_graph hA hh hs u v)
  have he (i j) : h^2*‖Q i j‖ ≤ A*B :=
    (mul_le_mul_of_nonneg_left (h₂ i j) (sq_nonneg _)).trans (scale_graph hA hh hs u v)
  have hr : (3:ℝ) ≤ 7/2 := by norm_num
  have hb : ‖u‖ ≤ B := le_add_of_nonneg_right (norm_nonneg _)
  have hi (i) := gradient b hc hh hs hb (hd i) (he i i) (hq.1 i) (hq.2.1 i i)
  have hj (i j) : h^2*‖trim 3 (Q i j)‖ ≤ A*B :=
    (mul_le_mul_of_nonneg_left (trim_norm _ _) (sq_nonneg _)).trans (he i j)
  refine ⟨trim 3 u,fun i => trim 3 (D i),fun i j => trim 3 (Q i j),
    trim_agrees hu (by norm_num),trim_zero _ _,
    fun i => ⟨restrict_derivative (hq.1 i) hr,trim_zero _ _⟩,
    fun i j => ⟨restrict_derivative (hq.2.1 i j) hr,trim_zero _ _⟩,?_⟩
  simp only [Fin.sum_univ_two]
  change _ ≤ (1+2*C*(2+3*A)+4*A)*B
  linarith only [(trim_norm 3 u).trans hb,hi 0,hi 1,hj 0 0,hj 0 1,hj 1 0,hj 1 1]

end Helmholtz.Nontrapping.ShellGain.Arc.Flat
end
