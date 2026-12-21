import Helmholtz.P1S6Frozen

/-! Lemma 6.3, lines 2513–2555. Class C. The incidence set is closed in the full z,ζ variables, with a quantitative inward sign and a uniform terminal time. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter P1Transport
open scoped Topology

variable {N b : ℝ}

def traced (N b : ℝ) := {x : E × E | x ∈ M.Layer N b ∧
  ∃ t : ℝ, 0 ≤ t ∧ ‖(M.frozen lee N b t x).1‖ ≤ 1/2}

omit [FiniteDimensional ℝ E] in
theorem closed_layer (N b : ℝ) : IsClosed (M.Layer N b) := by
  have hc : Continuous (fun y : E × E => energy M.r (M.Q N) b y) :=
    (continuous_snd.norm.pow 2).sub
      ((continuous_const.add (M.sr.continuous.comp continuous_fst)).add
        (continuous_const.mul ((M.sq N).continuous.comp continuous_fst)))
  exact isClosed_le hc.abs continuous_const

theorem closed_traced (adm : M.Admissible N b) : IsClosed (M.traced lee N b) := by
  have he : M.traced lee N b = Subtype.val '' (M.rays lee adm).reaches := by
    ext x
    constructor
    · exact fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
  rw [he]
  exact (M.closed_layer N b).isClosedEmbedding_subtypeVal.isClosedMap _
    (M.rays lee adm).closed_reaches

theorem trace_earlier {x : E × E} {t : ℝ} (ht : 0 ≤ t)
    (h : M.frozen lee N b t x ∈ M.traced lee N b) :
    x ∈ M.traced lee N b := by
  have he : |M.p N (pin b (M.frozen lee N b t x))| ≤ 1/8 := h.1
  rw [M.frozen_energy] at he
  obtain ⟨s,hs,hx⟩ := h.2
  rw [M.frozen_group] at hx
  exact ⟨he,t+s,add_nonneg ht hs,hx⟩

theorem terminal (adm : M.Admissible N b) {x : E × E} (hx : ‖x.1‖ ≤ 4) :
    M.frozen lee N b 19 x ∉ M.traced lee N b := by
  intro h
  have hh := M.trace_earlier lee (by norm_num : (0:ℝ) ≤ 19) h
  exact (M.rays lee adm).after_exit ⟨x,hh.1⟩ hx h.2

theorem inward (adm : M.Admissible N b) {x : E × E}
    (h : x ∈ M.traced lee N b) (lo : 2 ≤ ‖x.1‖) (hi : ‖x.1‖ ≤ 4) :
    inner ℝ x.1 x.2 < -(1/20) ∧ 1/2 ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 2 := by
  have hp : |‖x.2‖^2 - medium M.r (M.Q N) b x.1| ≤ 1/8 := h.1
  have hh := (M.rays lee adm).strict_sign ⟨x,h.1⟩ h.2 lo hi
  have hs := (M.rays lee adm).speed ⟨x,h.1⟩
  exact ⟨hh,by nlinarith [(abs_le.mp hp).1,(adm.range x.1).1,norm_nonneg x.2],hs⟩

#print axioms traced
#print axioms closed_layer
#print axioms closed_traced
#print axioms trace_earlier
#print axioms terminal
#print axioms inward
end Model
end Helmholtz.Instability.P1Flow

