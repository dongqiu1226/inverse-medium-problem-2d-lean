import Helmholtz.P1S6SequenceTransfer
import Helmholtz.P1S6WeylTerms

/-! Lemma 6.3, lines 2513–2555. Class C. The Weyl contraction on each b slice agrees with the full ambient directional derivatives. Only momentum and spatial directions occur. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

def freeze (b : ℝ) : Phase E → Phase E := pin b ∘ project

omit [FiniteDimensional ℝ E] in
theorem freeze_deriv (b : ℝ) (x : Phase E) :
    HasFDerivAt (freeze b) (embed.comp project) x :=
  (pin_jet b (project x)).comp x (project (E:=E)).hasFDerivAt

omit [FiniteDimensional ℝ E] in
theorem freeze_word {a : Phase E → ℝ} (ha : ContDiff ℝ ∞ a)
    (l : List (Phase E)) (hl : ∀ v ∈ l, par v = 0) (b : ℝ) :
    word l (a ∘ freeze b) = word l a ∘ freeze b := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have hv := hl v List.mem_cons_self
    have hi := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
    have he : (embed.comp project) v = v := by
      rcases v with ⟨z,w,b'⟩
      change b' = 0 at hv
      subst b'
      rfl
    funext x
    rw [word,hi]
    dsimp only
    have hd := (contDiff_infty_iff_fderiv.mp (word_smooth ha l)).1
    rw [fderiv_comp x (hd _) (freeze_deriv b x).differentiableAt,(freeze_deriv b x).fderiv,
      ContinuousLinearMap.comp_apply,he]
    rfl

variable (e : Fin 2 → E)

omit [FiniteDimensional ℝ E] in
theorem dirs_par {n : ℕ} (s : Fin n → Bool) (v : Fin n → Fin 2) :
    ∀ w ∈ dirs e s v, par w = 0 := by
  intro w hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  by_cases he : s i = true <;> simp only [he,if_true] <;> rfl

def sliceWeyl (n : ℕ) (a d : Slice E) (x : E × E) :=
  weyl e n (a ∘ project) (d ∘ project) (pin 0 x)

omit [FiniteDimensional ℝ E] in
theorem slice_exact {a d : Phase E → ℝ} (ha : ContDiff ℝ ∞ a) (hd : ContDiff ℝ ∞ d)
    (n : ℕ) (b : ℝ) (x : E × E) :
    sliceWeyl e n (a ∘ pin b) (d ∘ pin b) x = weyl e n a d (pin b x) := by
  change weyl e n (a ∘ freeze b) (d ∘ freeze b) (pin 0 x) = _
  unfold weyl
  apply congrArg (fun t => (n.factorial:ℝ)⁻¹*t)
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro s _
  rw [orderedTerm,freeze_word ha _ (dirs_par e s v),freeze_word hd _ (dirs_par e (transpose s) v)]
  rfl

#print axioms freeze
#print axioms freeze_deriv
#print axioms freeze_word
#print axioms dirs_par
#print axioms sliceWeyl
#print axioms slice_exact
end Model
end Helmholtz.Instability.P1Flow

