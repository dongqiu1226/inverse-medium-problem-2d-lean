import NextA1Letters

/-! Reassociate the cutoffs to the right. No number of factors and
no particular bracketing are supplied to the reference calculus. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
namespace Helmholtz.StaticConstruction.Standard

variable {m : ℝ → Plane → ℝ} {Q : Quantizer} {h : ℝ} {X Y : Op}
  {S T : Set Pair} {p q : List Letter}

def chain (m : ℝ → Plane → ℝ) : List Letter → Collection
  | [] => Unital
  | f :: r => Compose (atom m f) (chain m r)

theorem Algebra.chain (g : Algebra Q) (hm : UniformMetric m) (L : List Letter) :
    Expands Q (Standard.chain m L) := by
  induction L with
  | nil => exact g.one
  | cons f tail ih => exact g.product _ _ (g.atom hm f) ih

theorem join (hp : chain m p h X S) (hq : chain m q h Y T) :
    chain m (p ++ q) h (X*Y) (S ∩ T) := by
  induction p generalizing X S with
  | nil =>
    change X = 1 ∧ S = univ at hp
    rcases hp with ⟨rfl,rfl⟩
    simpa only [List.nil_append,one_mul,univ_inter] using hq
  | cons f p ih =>
    obtain ⟨A,B,U,V,ha,hb,rfl,rfl⟩ := hp
    exact ⟨A,B*Y,U,V ∩ T,ha,ih hb,mul_assoc _ _ _,inter_assoc _ _ _⟩

theorem from_footprint (hp : Footprint m h p X S) : chain m p h X S := by
  induction hp with
  | @single f X S hf =>
    exact ⟨X,1,closure S,univ,⟨S,hf,rfl⟩,⟨rfl,rfl⟩,(mul_one _).symm,
      (inter_univ _).symm⟩
  | split _ _ ih ik => exact join ih ik

theorem Algebra.words (g : Algebra Q) : WordExpansion := by
  intro m hm L n
  obtain ⟨D,_,hd⟩ := g.chain hm L n 0
  filter_upwards [eventually_ge_atTop D] with C hC
  filter_upwards [hd,self_mem_nhdsWithin] with h he hp
  have hh : 0 < h := hp
  refine ⟨Q h,g.zero _ hh,?_⟩
  intro X S hx
  obtain ⟨_,a,ha,hr⟩ := he _ _ (from_footprint hx)
  refine ⟨a,?_,hr.trans (mul_le_mul_of_nonneg_right hC
    (pow_nonneg (gap_nonneg hh) _))⟩
  intro j hj
  exact ⟨(ha j hj).1.continuous,(ha j hj).2.1⟩

end Helmholtz.StaticConstruction.Standard
end
