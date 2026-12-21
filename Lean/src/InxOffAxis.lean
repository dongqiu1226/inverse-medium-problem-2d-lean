import InxEvenGauge

/-!
TeX 2365–2385. The off-axis channel of the Born pairing vanishes
to odd order through D in the rapid-error quotient. This conclusion
uses the local commutator problem for one nonzero harmonic, propagation
within the off-axis cone and the compactly supported Green identities.
It imposes no parity hypotheses on the solution or its observations.
-/
noncomputable section

namespace Helmholtz.Instability.OffAxis
variable {E W : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
variable {L : Submodule ℂ (Op E)} {Z : ℤ → Op E} {P G q : Op E}
  {X K : Submodule ℂ E} {D : ℕ} {u : E}

/-- K is a space of patch-supported fields. The last two hypotheses
say G P y = y and ⟨v, P y⟩ = 0 for such y, using the bilinear
outgoing test convention of the paper. -/
theorem odd_output (hZ : PhaseLaw Z q) (hm : ClosedProducts L) (hq : q ∈ L)
    (hinv : InvertibleModes L Z P X D) (hl : Localized L Z X K)
    (hprop : Propagates L P G X) (hu : u ∈ X) (hcut : ∀ A ∈ L, A (P u) = 0)
    (hg : ∀ y ∈ K, G (P y) = y) (O : E →ₗ[ℂ] W) (ho : ∀ y ∈ K, O (P y) = 0)
    {j : ℕ} (hj : j < D) (hodd : (j+1)%2=1) :
    O (modulated Z q (born G (modulated Z q) u j)) = 0 := by
  obtain ⟨B,V,h⟩ := prepare hZ hm hq hinv
  obtain ⟨v,hv⟩ := even_solution h hprop hu
  have hs := mixed_remainder h hl hv hj
  rw [(hv.2.1 (j+1) hj).2 hodd,sub_zero] at hs
  have hbr : B (j+1) (P (v 0)) = 0 := by
    rw [hv.1]
    exact stencil_vanish hcut (h.2.2 j hj).1
  have he := intertwine h hj (fun i hi ↦ (hv.2.1 i (by omega)).1) hbr
    (fun i hi ↦ (hv.2.2 i (by omega)).2)
  rw [← mixing h hl hv hcut hg hj.le,← he]
  exact ho _ hs

theorem pairing_power (G Q : Op E) (u : E) (j : ℕ) :
    born G Q u j = ((G*Q)^j) u := by
  induction j with
  | zero => simp [born]
  | succ j ih => rw [born,ih,pow_succ',Module.End.mul_apply,Module.End.mul_apply]

theorem off_axis (R : ℕ) (hZ : PhaseLaw Z q) (hm : ClosedProducts L) (hq : q ∈ L)
    (hinv : InvertibleModes L Z P X (2*R)) (hl : Localized L Z X K)
    (hprop : Propagates L P G X) (hu : u ∈ X) (hcut : ∀ A ∈ L, A (P u) = 0)
    (hg : ∀ y ∈ K, G (P y) = y) (O : E →ₗ[ℂ] W) (ho : ∀ y ∈ K, O (P y) = 0)
    {d : ℕ} (hd : d < 2*R) (hodd : d%2=1) :
    let Q := modulated Z q
    O (Q (((G*Q)^(d-1)) u)) = 0 := by
  dsimp only
  have he := odd_output hZ hm hq hinv hl hprop hu hcut hg O ho
    (show d-1 < 2*R by omega) (by omega)
  rw [pairing_power] at he
  exact he

#print axioms odd_output
#print axioms pairing_power
#print axioms off_axis

end Helmholtz.Instability.OffAxis
end
