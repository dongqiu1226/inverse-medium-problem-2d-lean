import P1S5Action

/-!
Class C. Lemma 5.9, source/main.tex 3093–3104.
Estimate increments, allowing arbitrary finite compositions. The incoming
jet is controlled with no improvement. Every difference gains τ.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Real Set Helmholtz.Concentration.MetricPair
set_option maxHeartbeats 1350000

abbrev Family := GeneratorData → AngularJet → AngularJet
def diff (F : Family) : Family := fun a x i => F a x i-x i

def Step (D : ℕ) (A : ℝ) (F : Family) (c : ℝ → ℝ) :=
  ∀ ⦃B : ℝ⦄, 0 ≤ B → 0 ≤ c B ∧
    ∀ {h α τ : ℝ} {a : GeneratorData} {x : AngularJet},
      h ∈ Ioc 0 1 → τ ∈ Icc 0 1 → Gen a D h α A τ → Budget x D h α B →
      ∀ n r, n+r ≤ D → ‖F a x (n,r)‖ ≤ c B*h^(weight α n r+1/2)*τ

def Moves (D : ℕ) (A : ℝ) (F : Family) (c : ℝ → ℝ) := Step D A (diff F) c

variable {a : GeneratorData} {x : AngularJet} {h α τ A B : ℝ} {D : ℕ}
    {F G : Family} {c d : ℝ → ℝ}

theorem Step.add (hf : Step D A F c) (hg : Step D A G d) :
    Step D A (fun a x i => F a x i+G a x i) (fun b => c b+d b) := by
  intro B hb
  refine ⟨add_nonneg (hf hb).1 (hg hb).1,?_⟩
  intro h α τ a x hh ht ha hx n r hn
  rw [add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((hf hb).2 hh ht ha hx n r hn)
    ((hg hb).2 hh ht ha hx n r hn))

theorem Step.sub (hf : Step D A F c) (hg : Step D A G d) :
    Step D A (fun a x i => F a x i-G a x i) (fun b => c b+d b) := by
  intro B hb
  refine ⟨add_nonneg (hf hb).1 (hg hb).1,?_⟩
  intro h α τ a x hh ht ha hx n r hn
  rw [add_mul,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((hf hb).2 hh ht ha hx n r hn)
    ((hg hb).2 hh ht ha hx n r hn))

theorem Step.scale (hf : Step D A F c) (z : ℂ) :
    Step D A (fun a x i => z*F a x i) (fun b => ‖z‖*c b) := by
  intro B hb
  refine ⟨mul_nonneg (norm_nonneg _) (hf hb).1,?_⟩
  intro h α τ a x hh ht ha hx n r hn
  rw [norm_mul,mul_assoc (‖z‖) (c B),mul_assoc (‖z‖)]
  exact mul_le_mul_of_nonneg_left ((hf hb).2 hh ht ha hx n r hn) (norm_nonneg _)

theorem Moves.budget (hf : Moves D A F c)
    (hh : h ∈ Ioc 0 1) (ht : τ ∈ Icc 0 1) (ha : Gen a D h α A τ)
    (hb : 0 ≤ B) (hx : Budget x D h α B) : Budget (F a x) D h α (B+c B) :=
  fun n r hn => increment hh ht (hf hb).1 (hx n r hn) ((hf hb).2 hh ht ha hx n r hn)

theorem Step.comp (hf : Step D A F c) (hg : Moves D A G d) :
    Step D A (fun a x => F a (G a x)) (fun b => c (b+d b)) := by
  intro B hb
  obtain ⟨hc,he⟩ := hf (add_nonneg hb (hg hb).1)
  exact ⟨hc,fun hh ht ha hx => he hh ht ha (hg.budget hh ht ha hb hx)⟩

theorem Moves.comp (hf : Moves D A F c) (hg : Moves D A G d) :
    Moves D A (fun a x => F a (G a x)) (fun b => c (b+d b)+d b) := by
  unfold Moves at hf ⊢
  simpa only [diff,sub_add_sub_cancel] using! Step.add (Step.comp hf hg) hg

theorem Moves.bar (hf : Moves D A F c) :
    Moves D A (fun a => F (barData a)) c :=
  fun ⦃B⦄ hb => ⟨(hf hb).1,fun hh ht ha hx => (hf hb).2 hh ht ha.bar hx⟩

theorem forward (D : ℕ) (hA : 0 ≤ A) :
    Moves D A (fun a => action a) (moveCost D A) := by
  intro B hb
  refine ⟨cap_nonneg _ _,?_⟩
  intro h α τ a x hh ht ha hx n r hn
  exact evolve_bound hh ht hA hb ha hx (t:=1) (by norm_num) hn

theorem backward (D : ℕ) (hA : 0 ≤ A) :
    Moves D A (fun a => (action a).symm) (moveCost D A) := by
  intro B hb
  refine ⟨cap_nonneg _ _,?_⟩
  intro h α τ a x hh ht ha hx n r hn
  exact evolve_bound hh ht hA hb ha hx (t:=-1) (by norm_num) hn

#print axioms Step.add
#print axioms Step.sub
#print axioms Step.scale
#print axioms Moves.budget
#print axioms Step.comp
#print axioms Moves.comp
#print axioms Moves.bar
#print axioms forward
#print axioms backward
end Helmholtz.P1S5Flow
end
