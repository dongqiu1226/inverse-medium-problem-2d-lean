import NextA2Jet
import CoMovingJet

/-! Finite choice of reference media. The index of the reference
only depends on the first, unsmoothed medium. It is unchanged under
any subsequent rescaling of h. Cover the empty class as well. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter Metric
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (FirstBound HolderGrad)
open Helmholtz.Paper.SmoothFamily (full_near)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.Concentration.Virial (C1Close flatOutside)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (NearBall)
open Helmholtz.WaveWindow.Control (LimitCompact)
open Helmholtz.Data (Medium)
open Helmholtz.HourD (media)
open scoped ContDiff Topology

abbrev Coeff := Plane → ℝ
abbrev JetDisk := ↥(closedBall (0:Plane) 3)
local instance diskCompact : CompactSpace JetDisk :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

abbrev JetMap := C(JetDisk, ℝ × (Plane →L[ℝ] ℝ))

variable {G : Set Coeff} {S : Set Medium} {m n p : Coeff} {r d ε δ : ℝ}

def jet (hd : ∀ m ∈ G, ContDiff ℝ 1 m) (m : G) : JetMap :=
  ⟨fun x => (m.val x.val,fderiv ℝ m.val x.val),
    (((hd m.val m.property).continuous.prodMk
      ((hd m.val m.property).continuous_fderiv one_ne_zero)).comp continuous_subtype_val)⟩

theorem jet_dist (hd : ∀ m ∈ G, ContDiff ℝ 1 m) (m n : G) (he : 0 ≤ ε) :
    dist (jet hd n) (jet hd m) ≤ ε ↔ NearBall m.val n.val 3 ε := by
  rw [ContinuousMap.dist_le he]
  have heq (z : JetDisk) : dist (jet hd n z) (jet hd m z) =
      max |n.val z.val-m.val z.val| ‖fderiv ℝ n.val z.val-fderiv ℝ m.val z.val‖ := by
    rw [Prod.dist_eq,Real.dist_eq,dist_eq_norm] <;> rfl
  constructor
  · intro h x hx
    let z : JetDisk := ⟨x,by simpa using hx⟩
    exact max_le_iff.mp ((heq z).symm.trans_le (h z))
  intro h z
  rw [heq,max_le_iff]
  exact h z.val (mem_closedBall_zero_iff.mp z.property)

theorem jet_compact (hc : LimitCompact G G) (hd : ∀ m ∈ G, ContDiff ℝ 1 m) :
    IsCompact (range (jet hd)) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro f hf
  choose a ha using hf
  obtain ⟨φ,hφ,m,hm,ht⟩ := hc (fun i => (a i).val) (fun i => (a i).property)
  let z : G := ⟨m,hm⟩
  refine ⟨jet hd z,mem_range_self _,φ,hφ,?_⟩
  refine (Metric.tendsto_nhds (u := f ∘ φ) (a := jet hd z) (f := atTop)).mpr ?_
  intro ε he
  filter_upwards [ht (ε/2) (half_pos he)] with i hi
  rw [Function.comp_apply,← ha]
  exact lt_of_le_of_lt ((jet_dist hd z (a (φ i)) (half_pos he).le).mpr hi) (half_lt_self he)

theorem close_mono (h : C1Close m n r) (hr : r ≤ ε) : C1Close m n ε :=
  fun x => ⟨(h x).1.trans hr,(h x).2.trans hr⟩

theorem close_symm (h : C1Close m n r) : C1Close n m r := by
  intro x
  rw [abs_sub_comm,norm_sub_rev]
  exact h x

theorem close_triangle (h : C1Close m n r) (h' : C1Close n p d) : C1Close m p (r+d) := by
  intro x
  exact ⟨(abs_sub_le _ (n x) _).trans (add_le_add (h x).1 (h' x).1),
    (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ n x) _).trans
      (add_le_add (h x).2 (h' x).2)⟩

theorem finite_centres (hc : LimitCompact G G) (hd : ∀ m ∈ G, ContDiff ℝ 1 m)
    (hf : ∀ m ∈ G, flatOutside m 1) (r : G → ℝ) (hr : ∀ a, 0 < r a) :
    ∃ (M : ℕ) (w : Fin M → G), ∀ n ∈ G, ∃ i, C1Close n (w i).val (r (w i)/4) := by
  classical
  let U := fun m : G => ball (jet hd m) (r m/4)
  have hcov : range (jet hd) ⊆ ⋃ m, U m := by
    rintro _ ⟨m,rfl⟩
    exact mem_iUnion.mpr ⟨m,mem_ball_self (div_pos (hr m) (by norm_num))⟩
  obtain ⟨J,hJ⟩ := (jet_compact hc hd).elim_finite_subcover U (fun _ => isOpen_ball) hcov
  let M := Fintype.card ↥J
  let e : Fin M ≃ ↥J := (Fintype.equivFin ↥J).symm
  let w := fun i => (e i).val
  refine ⟨M,w,?_⟩
  intro n hn
  let v : G := ⟨n,hn⟩
  obtain ⟨m,hm⟩ := mem_iUnion.mp (hJ (mem_range_self v))
  obtain ⟨hj,h⟩ := mem_iUnion.mp hm
  let i := e.symm ⟨m,hj⟩
  have hi : w i = m := by simp [w,i]
  refine ⟨i,?_⟩
  rw [hi]
  have hpos : 0 < r m/4 := div_pos (hr _) (by norm_num)
  have hn' := (jet_dist hd m v hpos.le).mp (mem_ball.mp h).le
  intro x
  have he := full_near hpos (hf n hn) (hf _ m.property) hn' x
  rw [Real.dist_eq,dist_eq_norm] at he
  exact he

theorem common_small {M : ℕ} (v : Fin M → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ v i := by
  classical
  let S := insert (1:ℝ) (Finset.univ.image v)
  obtain ⟨x,hx,hx'⟩ := Finset.exists_min_image S id ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨x,?_,fun i => hx' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v
    (Finset.mem_univ i)))⟩
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact zero_lt_one
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact hv i

theorem common_large {M : ℕ} (v : Fin M → ℝ) : ∃ a : ℝ, 1 ≤ a ∧ ∀ i, v i ≤ a := by
  classical
  let S := insert (1:ℝ) (Finset.univ.image v)
  obtain ⟨x,hx,hx'⟩ := Finset.exists_max_image S id ⟨1,Finset.mem_insert_self _ _⟩
  exact ⟨x,hx' _ (Finset.mem_insert_self _ _),fun i =>
    hx' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ i)))⟩

end Helmholtz.Nontrapping.ShellGain.Arc
end
