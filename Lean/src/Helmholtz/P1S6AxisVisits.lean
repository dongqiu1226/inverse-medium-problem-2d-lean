import Helmholtz.P1S6AxisBarrier
import Helmholtz.P1S6AxisMonotone
import Helmholtz.P1S6AxisStrip

/-! Lemma 6.2, lines 2224–2237, 2374–2382. Class C. Two patch visits with a near-axis covector at either endpoint have identical signed horizontal momentum. The interval between them is entirely inside the flat strip. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))


variable {e d : E} {a b w c s : ℝ}

theorem visit_path (hs : M.Channel e d a b w c) {x y : E × E} (hx : M.Char x)
    (hu : InStrip e d x.1 a b w) (hv : InStrip e d y.1 a b w)
    (ht : s ∈ Ioc 0 19) (he : M.frozen lee 1 0 s x = y)
    (hp : c ≤ |inner ℝ e x.2| ∨ c ≤ |inner ℝ e y.2|) :
    inner ℝ e y.2 = inner ℝ e x.2 ∧
    inner ℝ e y.1 - inner ℝ e x.1 = 2 * inner ℝ e x.2 * s ∧
    ∀ r ∈ Icc 0 s, InStrip e d (M.frozen lee 1 0 r x).1 a b w ∧
        inner ℝ e (M.frozen lee 1 0 r x).2 = inner ℝ e x.2 := by
  let g := fun t => M.frozen lee 1 0 t x
  let X := fun t => inner ℝ e (g t).1
  let Y := fun t => inner ℝ d (g t).1
  let P := fun t => inner ℝ e (g t).2
  have hg : g 0 = x := M.frozen_init lee 1 0 x
  have hg' : g s = y := he
  have ha : X 0 ∈ Ioo a b := by unfold X; rw [hg]; exact hu.1
  have hb : X s ∈ Ioo a b := by unfold X; rw [hg']; exact hv.1
  obtain ⟨q,hq,hp',hw⟩ : ∃ q ∈ Icc 0 s, c ≤ |P q| ∧ |Y q| ≤ w := by
    rcases hp with hp|hp
    · refine ⟨0,⟨le_rfl,ht.1.le⟩,?_⟩
      unfold P Y
      rw [hg]
      exact ⟨hp,hu.2.le⟩
    refine ⟨s,⟨ht.1.le,le_rfl⟩,?_⟩
    unfold P Y
    rw [hg']
    exact ⟨hp,hv.2.le⟩
  have hi : ∀ r ∈ Icc 0 s, X r ∈ Ioo a b :=
    Axis.between ht.2 hq (hs.aperture.trans hp') (M.axis_pos lee e x) (M.axis_mom lee e x)
      (fun r => hs.small _) ha hb
  have hx' : Continuous X := continuous_iff_continuousAt.mpr fun r =>
    (M.axis_pos lee e x r).continuousAt
  have hy' : Continuous Y := continuous_iff_continuousAt.mpr fun r =>
    (M.axis_pos lee d x r).continuousAt
  have ht' := Axis.barrier hq hp' hw hx' hy' (M.axis_mom lee e x) hi
    (fun r => M.transverse_edge hs (M.char_flow lee hx r))
    (fun r ha hb => hs.flat _ ⟨ha,hb⟩)
  have hp₀ : P 0 = P q := (ht' 0 ⟨le_rfl,ht.1.le⟩).2
  have hps : P s = P 0 := (ht' s ⟨ht.1.le,le_rfl⟩).2.trans hp₀.symm
  have hX : X s - X 0 = 2 * P 0 * s :=
    Axis.displacement ht.1 (M.axis_pos lee e x)
      (fun r hr => (ht' r hr).2.trans hp₀.symm)
  have h₀ : P 0 = inner ℝ e x.2 := by unfold P;rw [hg]
  rw [h₀] at hps hX
  unfold P at hps
  unfold X at hX
  rw [hg'] at hps hX
  rw [hg] at hX
  exact ⟨hps,hX,fun r hr => ⟨⟨hi r hr,(ht' r hr).1⟩,(ht' r hr).2.trans (hp₀.symm.trans h₀)⟩⟩


#print axioms visit_path
end Model
end Helmholtz.Instability.P1Flow

