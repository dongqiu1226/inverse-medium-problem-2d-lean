import Helmholtz.P1S5Partial

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
If every vertical derivative through order N vanishes on a horizontal
line segment, restriction to a moving intercept through its midpoint
has the same zero N-jet. This is a local real chain rule.
-/
noncomputable section
namespace Helmholtz.P1S5Partial
open Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1650000

def Contact (N : ℕ) (t p : ℝ) (F : Map) :=
  ∀ k ≤ N, (fun u => vertical F k (u,p)) =ᶠ[𝓝 t] (fun _ => 0)

variable {t p : ℝ} {F : Map} {n k : ℕ} {b : ℝ → ℝ}

theorem Contact.dy (hc : Contact (n+1) t p F) : Contact n t p (D Y F) := by
  intro k hk
  change (fun u => vertical (vertical F 1) k (u,p)) =ᶠ[𝓝 t] _
  rw [merge]
  exact hc _ (by omega)

theorem Contact.dx (hc : Contact (n+1) t p F)
    (hf : ContDiffAt ℝ (n+1 : ℕ) F (t,p)) : Contact n t p (D T F) := by
  intro k hk
  have ht : ContinuousAt (fun u => (u,p)) t := by fun_prop
  filter_upwards [(hc k (by omega)).eventuallyEq_nhds,
    ht.eventually (hf.eventually (by simp))] with u hu hv
  have hm : ContDiffAt ℝ (k+1 : ℕ) F (u,p) :=
    hv.of_le (by exact_mod_cast Nat.succ_le_succ hk)
  have hd := (smooth (k:=k) (n:=1) (F:=F) (z:=(u,p))
    (by rwa [Nat.add_comm])).differentiableAt (by simp)
  have he : HasDerivAt (fun s => (s,p)) T u :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  rw [commute hm]
  exact (hd.hasFDerivAt.comp_hasDerivAt (f:=fun s => (s,p)) u he).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hu)

theorem graph_chain (hf : ContDiffAt ℝ 1 F (t,b t)) (hb : ContDiffAt ℝ 1 b t) :
    deriv (fun u => F (u,b u)) t =
      D T F (t,b t) + ((deriv b t : ℝ):ℂ)*D Y F (t,b t) := by
  have ht := (hasDerivAt_id' t).prodMk (hb.differentiableAt (by simp)).hasDerivAt
  have he := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f:=fun s => (s,b s)) t ht
  have hu : ((1,deriv b t) : ℝ × ℝ) = T + deriv b t • Y := by
    ext <;> simp [T,Y]
  rw [hu,map_add,map_smul,Complex.real_smul] at he
  exact he.deriv

theorem along_graph (hf : ContDiffAt ℝ n F (t,b t)) (hb : ContDiffAt ℝ n b t)
    (hc : Contact n t (b t) F) (hk : k ≤ n) :
    iteratedDeriv k (fun u => F (u,b u)) t = 0 := by
  induction n generalizing F k with
  | zero =>
    rw [show k=0 by omega,iteratedDeriv_zero]
    exact (hc 0 le_rfl).eq_of_nhds
  | succ n ih =>
    cases k with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (hc 0 (Nat.zero_le _)).eq_of_nhds
    | succ k =>
      let f := fun u => D T F (u,b u)
      let g := fun u => D Y F (u,b u)
      let v := fun u => ((deriv b u : ℝ):ℂ)
      have hbn : ContDiffAt ℝ n b t := hb.of_le (by exact_mod_cast Nat.le_succ n)
      have ht : ContDiffAt ℝ n (fun u => (u,b u)) t := contDiffAt_id.prodMk hbn
      have hm : ContDiffAt ℝ n f t := ContDiffAt.comp t (g:=D T F) (regular hf T) ht
      have hn : ContDiffAt ℝ n g t := ContDiffAt.comp t (g:=D Y F) (regular hf Y) ht
      have hv : ContDiffAt ℝ n v t := by
        have h : ContDiffAt ℝ n (deriv b) t := hb.derivWithin (by simp)
        exact Complex.ofRealCLM.contDiff.contDiffAt.comp t h
      have he : deriv (fun u => F (u,b u)) =ᶠ[𝓝 t] f + v*g := by
        filter_upwards [ht.continuousAt.eventually (hf.eventually (by simp)),
          hb.eventually (by simp)] with u hu hu'
        exact graph_chain (hu.of_le (by norm_cast; omega)) (hu'.of_le (by norm_cast; omega))
      have hkn : (k:ℕ∞ω) ≤ n := by exact_mod_cast Nat.le_of_succ_le_succ hk
      rw [iteratedDeriv_succ',he.iteratedDeriv_eq,iteratedDeriv_add (g:=v*g) (hm.of_le hkn)
        ((hv.mul hn).of_le hkn),iteratedDeriv_mul (hv.of_le hkn) (hn.of_le hkn)]
      have hz : iteratedDeriv k f t = 0 :=
        ih (regular hf T) hbn (hc.dx hf) (by omega)
      rw [hz,zero_add]
      apply Finset.sum_eq_zero
      intro i _
      have hh : iteratedDeriv (k-i) g t = 0 :=
        ih (regular hf Y) hbn hc.dy (by omega)
      rw [hh,mul_zero]

#print axioms Contact.dy
#print axioms Contact.dx
#print axioms graph_chain
#print axioms along_graph
end Helmholtz.P1S5Partial
end
