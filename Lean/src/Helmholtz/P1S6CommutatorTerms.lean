import Helmholtz.P1S6SpatialCut

/-! Lemma 6.3, lines 2513–2555. Class C. The spatial cutoff commutes with every higher Weyl coefficient. The Hamilton bracket contributes exactly one boundary term. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

def localize (a : Phase E → ℝ) := ((γ E) ∘ pos) * a

omit [FiniteDimensional ℝ E] in
theorem word_localize {a : ℝ → Phase E → ℝ} (ha : Moderate a) {N : ℝ} (hn : 1 ≤ N)
    (l : List (Phase E)) (hl : ∀ v ∈ l, pos v = 0) :
    word l (localize (a N)) = localize (word l (a N)) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have hv := hl v List.mem_cons_self
    have hi := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
    funext x
    have hγ := ((γ E).contDiffAt (n:=1) (x:=pos x)).differentiableAt (by norm_num)
    have hw := (contDiff_infty_iff_fderiv.mp ((ha.ordered l).smooth N hn)).1
    rw [word,hi,word]
    unfold localize
    dsimp only
    rw [fderiv_mul (hγ.comp x (pos (E:=E)).differentiableAt) (hw x),
      fderiv_comp x hγ (pos (E:=E)).differentiableAt,(pos (E:=E)).hasFDerivAt.fderiv]
    simp [hv]

omit [FiniteDimensional ℝ E] in
theorem D_localize {a : ℝ → Phase E → ℝ} (ha : Moderate a) {N : ℝ} (hn : 1 ≤ N)
    (e : Fin 2 → E) (j : ℕ) (x : Phase E) :
    M.D e j N (localize (a N)) x = γ E (pos x) * M.D e j N (a N) x := by
  unfold D
  rw [mul_left_comm (γ E (pos x))]
  apply congrArg (fun u => weight j * u)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  unfold monomial
  have he : ∀ w ∈ frequencyWord e v, pos w = 0 := by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    rfl
  rw [word_localize ha hn _ he,localize,Pi.mul_apply,Function.comp_apply]
  ring

theorem H_localize {a : ℝ → Phase E → ℝ} (ha : Moderate a) {N : ℝ} (hn : 1 ≤ N)
    (b : ℝ) (x : E × E) :
    M.H N b (localize (a N)) x =
      γ E x.1 * M.H N b (a N) x + a N (pin b x) * fderiv ℝ (γ E) x.1 ((2:ℝ) • x.2) := by
  let U := ContinuousLinearMap.fst ℝ E E
  have hγ := ((γ E).contDiffAt (n:=1) (x:=U x)).differentiableAt (by norm_num)
  have hu : DifferentiableAt ℝ U x := U.differentiableAt
  have hw := (contDiff_infty_iff_fderiv.mp (ha.smooth N hn)).1
  have hd : DifferentiableAt ℝ (a N ∘ pin b) x :=
    (hw _).comp x (pin_jet b x).differentiableAt
  have he : localize (a N) ∘ pin b = (γ E ∘ U) * (a N ∘ pin b) := rfl
  unfold H
  rw [he,fderiv_mul (hγ.comp x hu) hd,
    fderiv_comp x hγ hu,U.hasFDerivAt.fderiv]
  rfl

#print axioms localize
#print axioms word_localize
#print axioms D_localize
#print axioms H_localize
end Model
end Helmholtz.Instability.P1Flow

