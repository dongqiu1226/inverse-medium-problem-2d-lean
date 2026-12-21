import FinishAOrder

/-! Recover amplitudes with constant exterior values by expansion
of their actual operators. The scalar product uv Q stays exact at
every order. No operator norm of an exterior correction is estimated
using a compact support approximation. -/
set_option maxHeartbeats 600000
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Test
open scoped ContDiff InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {a b q : Pair → ℝ} {h R : ℝ}

theorem residue_split (a b : Pair → ℝ) (u v : ℝ) :
    residue (u*v) (plusConstant u a * plusConstant v b) = a*b + v • a + u • b := by
  funext z
  simp only [residue,plusConstant,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem principal_split (s : Side) (hh : 0 < h) (Q : Op) (hq : ContDiff ℝ ∞ q)
    (ha : Limited R a) (hb : Limited R b) (u v : ℝ) :
    zeroAndOne s h Q q (plusConstant u a) (plusConstant v b) (u*v) =
      (u*v) • Q + (leading s h q (a*b) (adjointTerm a b) +
        v • leading s h q a (mixedTrace a) + u • leading s h q b 0) := by
  have ht := limited_trace ha
  have had := limited_adj ha hb.smooth
  have hp := ha.mul hb.smooth
  have hz := Limited.zero R
  rw [reduced,residue_split,offset_adj ha.smooth hb.smooth,
    leading_add s hh hq (hp.add (ha.smul v)) (hb.smul u) (had.add (ht.smul v)) (hz.smul u),
    leading_add s hh hq hp (ha.smul v) had (ht.smul v),
    leading_smul s hh hq ha ht,leading_smul s hh hq hb hz]

theorem operator_split (s : Side) (h : ℝ) (Q : Op) (a b : Pair → ℝ) (u v : ℝ) :
    s.place Q ((quantizeConstant h u a)† * quantizeConstant h v b) =
      (u*v) • Q + (s.place Q ((action h a)† * action h b) +
        v • s.place Q ((action h a)†) + u • s.place Q (action h b)) := by
  let : StarModule ℝ Op :=
    ⟨fun r L => by
      rw [star_trivial r,← algebraMap_smul ℂ r,← algebraMap_smul ℂ r,star_smul]
      simp⟩
  have he : (quantizeConstant h u a)† = u • (1:Op) + (action h a)† := by
    rw [quantizeConstant,← star_eq_adjoint,star_add,star_smul,star_trivial,star_one]
    rfl
  rw [he,quantizeConstant]
  cases s <;> simp only [Side.place,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,smul_add,smul_smul,mul_comm v u] <;> abel

theorem combine_order {m : ℝ → Plane → ℝ} {L N F : ℕ} {D : ℝ}
    (s : Side) (hh : 0 < h) (Q : Op) (hq : ContDiff ℝ ∞ q)
    (ha : Limited R a) (hb : Limited R b) (u v : ℝ)
    (pair : Taylor m a b h L N F D (s.place Q ((action h a)† * action h b))
      (leading s h q (a*b) (adjointTerm a b)))
    (first : Taylor m a b h L N F D (s.place Q ((action h a)†))
      (leading s h q a (mixedTrace a)))
    (second : Taylor m a b h L N F D (s.place Q (action h b))
      (leading s h q b 0)) :
    Taylor m a b h L N F (D+|v| * D+|u| * D)
      (s.place Q ((quantizeConstant h u a)† * quantizeConstant h v b))
      (zeroAndOne s h Q q (plusConstant u a) (plusConstant v b) (u*v)) := by
  rw [operator_split,principal_split s hh Q hq ha hb]
  exact ((pair.add (first.smul hh v) hh).add (second.smul hh u) hh).shift _

end Helmholtz.StaticConstruction.Standard.Fixed
end
