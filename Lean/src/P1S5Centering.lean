import P1S5Binomial
import Helmholtz.P1S5Follow
import Helmholtz.P1S5Residue

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
The two angular endpoints share an intercept but traverse different
base graphs. Translate both generator jets to that same fixed
intercept before carrying out the formal substitution.
-/
noncomputable section
namespace Helmholtz.P1S5Taylor
open Helmholtz.Concentration.MetricPair Helmholtz.P1S5Partial Polynomial Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1800000

def traceData (F : P1S5Partial.Map) (b : ℝ → ℝ) (t : ℝ) : GeneratorData :=
  fun k l => iteratedDeriv l (fun u => vertical F k (u,b u)) t
def axisData (F : P1S5Partial.Map) (t p : ℝ) : GeneratorData :=
  traceData F (fun _ => p) t
def increment (J : ℕ) (a : ℕ → ℂ) (t : ℝ) (b : ℝ → ℝ) :=
  follow J a t (fun u => (b u:ℂ)) - C (b t:ℂ)

variable {F : P1S5Partial.Map} {b : ℝ → ℝ} {t : ℝ} {J k : ℕ}

theorem starts_increment (J : ℕ) (a : ℕ → ℂ) (t : ℝ) (b : ℝ → ℝ) :
    Starts 1 (increment J a t b) := by
  apply Starts.one
  rw [increment,follow,coeff_sub,curve_zero,coeff_C_zero,iteratedDeriv_zero,sub_self]

theorem mixed_smooth (hf : ContDiffAt ℝ (3*J : ℕ) F (t,b t)) (hk : k ≤ J) :
    ContDiffAt ℝ (2*J : ℕ) (vertical F k) (t,b t) :=
  smooth (hf.of_le (by exact_mod_cast (show 2*J+k ≤ 3*J by omega)))

theorem center_curve (hf : ContDiffAt ℝ (3*J : ℕ) F (t,b t)) (hk : k ≤ J)
    (hb : ContDiffAt ℝ J b t) (a : ℕ → ℂ) :
    curve J a (traceData F b t k) =
    follow J a t (fun u => P1S5Partial.approx (vertical F k) J (b t) (u,b u)) := by
  unfold follow curve
  apply Finset.sum_congr rfl
  intro l hl
  have he := graph_approx (mixed_smooth hf hk) hb
    (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
  simp only [traceData,he]

theorem centered (hf : ContDiffAt ℝ (3*J : ℕ) F (t,b t)) (hb : ContDiffAt ℝ J b t)
    (a : ℕ → ℂ) :
    isCentered J a (traceData F b t) (axisData F t (b t)) (increment J a t b) := by
  intro k hk
  let v := fun u => (b u:ℂ)
  let w := v - fun _ => (b t:ℂ)
  let u := fun i s => vertical F (k+i) (s,b t)
  let g := fun i s => ((i.factorial:ℂ)⁻¹) * (u i s * (w s)^i)
  have hv : ContDiffAt ℝ J v t := Complex.ofRealCLM.contDiff.contDiffAt.comp t hb
  have hw : ContDiffAt ℝ J w t := hv.sub contDiffAt_const
  have hu (i : ℕ) (hi : i ∈ Finset.range (J+1)) : ContDiffAt ℝ J (u i) t := by
    have ht := smooth_term (mixed_smooth hf hk) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [merge] at ht
    exact ContDiffAt.comp t (g:=vertical F (k+i)) ht
      (show ContDiffAt ℝ J (fun s => (s,b t)) t from contDiffAt_id.prodMk contDiffAt_const)
  have hg (i : ℕ) (hi : i ∈ Finset.range (J+1)) : ContDiffAt ℝ J (g i) t :=
    contDiffAt_const.mul ((hu i hi).mul (hw.pow i))
  have he : (fun s => P1S5Partial.approx (vertical F k) J (b t) (s,b s)) =
      fun s => ∑ i ∈ Finset.range (J+1), g i s := by
    funext s
    simp only [P1S5Partial.approx,ordinary,merge]
    rfl
  rw [center_curve hf hk hb,he,follow_sum hg]
  apply Same.sum
  intro i hi
  have hs : follow J a t w = increment J a t b := by
    unfold w
    rw [follow_sub hv contDiffAt_const,follow_const]
    rfl
  have ht := (follow_mul (hu i hi) (hw.pow i) a).trans
    ((Same.refl _).mul (follow_pow hw a i))
  rw [hs] at ht
  unfold g
  rw [follow_scale,mul_assoc]
  exact (Same.refl _).mul ht

#print axioms starts_increment
#print axioms mixed_smooth
#print axioms center_curve
#print axioms centered
end Helmholtz.P1S5Taylor
end
