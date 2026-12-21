import RealModal

/- Passage from the unconditional two-dimensional Fourier expansion
to the triangular partial sums used by the angular selection argument.
Axis coefficients are included once in the grouped Fourier block. -/
noncomputable section
namespace Helmholtz.Simple.ModeEstimate
open Helmholtz.Data Helmholtz.P1S5Flow Filter
open scoped Topology

def triangle (L : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range L).product (Finset.range L)).filter (fun z => z.1 + z.2 < L)

theorem triangle_mem (i j L : ℕ) : (i,j) ∈ triangle L ↔ i+j < L := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show i < L by omega),
    Finset.mem_range.mpr (show j < L by omega)⟩

theorem triangle_cofinal : Tendsto triangle atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [eventually_gt_atTop (s.sup fun z : ℕ × ℕ => z.1+z.2)] with L h
  intro z hz
  exact (triangle_mem z.1 z.2 L).mpr (lt_of_le_of_lt
    (Finset.le_sup (f:=fun z : ℕ × ℕ => z.1+z.2) hz) h)

def grouped (P : Projection) (f : Pattern) (z : ℕ × ℕ) :=
  ∑ s : Bool, ∑ t : Bool, P z.1 z.2 s t f

theorem triangular_sum (P : Projection) (f : Pattern) (L : ℕ) :
    (∑ p ∈ Finset.range L, shell (project P f) p) =
      ∑ z ∈ triangle L, grouped P f z := by
  unfold shell
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun z _ => (z.2, z.1 - z.2)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_sigma,Finset.mem_range] at hz
    rw [triangle_mem]
    omega
  · rintro ⟨p,i⟩ hi ⟨q,j⟩ hj he
    simp only [Finset.mem_sigma,Finset.mem_range] at hi hj
    simp only [Prod.mk.injEq] at he
    have h : p = q := by omega
    subst q
    rw [he.1]
  · rintro ⟨i,j⟩ hz
    rw [triangle_mem] at hz
    refine ⟨⟨i+j,i⟩,?_,?_⟩
    · simp only [Finset.mem_sigma,Finset.mem_range]
      omega
    · simp
  · intro z _
    rfl

theorem reconstruct_grouped {P : Projection}
    (h : ∀ f : Pattern, HasSum (grouped P f) f) : Reconstruction P := by
  intro f
  have ht : Tendsto (fun s : Finset (ℕ × ℕ) => ∑ z ∈ s, grouped P f z) atTop (𝓝 f) := h f
  exact (ht.comp triangle_cofinal).congr' (Eventually.of_forall fun L =>
    (triangular_sum P f L).symm)

theorem modal_of_grouped {P : Projection} {l : ℕ} {β ε : ℝ} {F : Forward}
    (h : ∀ f : Pattern, HasSum (grouped P f) f)
    (hr : RotationLaw (smallClass l β ε) F P)
    (d : DiskResponse (smallClass l β ε) F P) : ModalInput F l β ε :=
  modal_of_response (reconstruct_grouped h) hr d
end Helmholtz.Simple.ModeEstimate
end
