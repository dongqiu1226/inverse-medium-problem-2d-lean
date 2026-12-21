import InxLifted
import InxOffAxis
import InxReadout

/-!
TeX 2339–2385. Combine the two-scale symbol division, the finite
normal form, the outgoing equation and the readout quotient. The
classical symbolic and propagation duties remain explicit. In
particular no estimate of an odd Born term is an input.
-/
noncomputable section

namespace Helmholtz.Instability.OffAxis
variable {S I E Ω : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup E] [Module ℂ E]
  {p : Jets S I} {J : ℕ} {c R : ℝ}
  {L : Submodule ℂ (Op E)} {Z : ℤ → Op E} {P M W Y H G q : Op E}
  {X K : Submodule ℂ E} {T U : Action S} {Q : Family S →+ Op E} {hp : Chart p c R}

/-- The incidence u and outgoing test O represent whole families in
the parameter directions Ω. Both occur before the decay order A.
The potential is (Z₁+Z₋₁) q, including the factor one half in q. -/
theorem normal_output (law : LeftRules hp J L P M W Y H X T U Q)
    (phase : PhaseDifferentiation P Y M W Z) (hc : 0 < c) (hR : 0 ≤ R) (hJ : 3 ≤ J)
    (hZ : PhaseLaw Z q) (hm : ClosedProducts L) (hq : q ∈ L)
    (hl : Localized L Z X K) (hprop : Propagates L P G X)
    {u : E} (hu : u ∈ X) (hcut : ∀ A ∈ L, A (P u) = 0)
    (hg : ∀ y ∈ K, G (P y) = y) (O : E →ₗ[ℂ] Readout J Ω) (ho : ∀ y ∈ K, O (P y) = 0)
    {r d : ℕ} (hd : d < 2*r) (hodd : d%2=1) {f : Values Ω}
    (hf : observe J Ω f =
      O (modulated Z q (((G*modulated Z q)^(d-1)) u))) : Flat J f := by
  have hi := invertible law phase hc hR (by omega : 0 < J) (2*r)
  exact observed_zero.mp (hf.trans
    (off_axis r hZ hm hq hi hl hprop hu hcut hg O ho hd hodd))

theorem bilinear_split {f g h v : Values Ω} (he : v=f+g+h)
    (hf : Flat J f) (hg : Flat J g) (hh : Flat J h) : Flat J v := by
  rw [he]
  exact (hf.add hg).add hh

theorem uniform_odd {r : ℕ} {f : ℕ → Values Ω}
    (hf : ∀ d : ℕ, d < 2*r → d%2=1 → Flat J (f d))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧ ∀ N : ℕ, M ≤ N → 1 ≤ N →
    ∀ k : ℝ, Band J N k → ∀ d : ℕ, d < 2*r → d%2=1 →
    ∀ i, ‖f d N k i‖ ≤ C*(N:ℝ)^(-A) := by
  classical
  have h (d : ℕ) : ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧ ∀ N : ℕ, M ≤ N → 1 ≤ N →
      ∀ k : ℝ, Band J N k → d < 2*r → d%2=1 →
      ∀ i, ‖f d N k i‖ ≤ C*(N:ℝ)^(-A) := by
    by_cases he : d < 2*r ∧ d%2=1
    · obtain ⟨C,M,hC,hM⟩ := (hf d he.1 he.2).orderN hA
      exact ⟨C,M,hC,fun N hn hN k hk _ _ ↦ hM N hn hN k hk⟩
    · exact ⟨1,0,one_pos,fun _ _ _ _ _ hd ho ↦ False.elim (he ⟨hd,ho⟩)⟩
  choose C M hh using h
  let s := Finset.range (2*r)
  have hn (i : ℕ) (_ : i ∈ s) : 0 ≤ C i := (hh i).1.le
  have hp' : 0 ≤ ∑ i ∈ s, C i := Finset.sum_nonneg hn
  refine ⟨(∑ i ∈ s, C i)+1,s.sup M,by positivity,?_⟩
  intro N hN hn' k hk d hd ho i
  have he : d ∈ s := Finset.mem_range.mpr hd
  refine ((hh d).2 N ((Finset.le_sup (f := M) he).trans hN) hn' k hk hd ho i).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum hn he).trans (by linarith)) (by positivity)

#print axioms normal_output
#print axioms bilinear_split
#print axioms uniform_odd

end Helmholtz.Instability.OffAxis
end
