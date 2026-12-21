import Helmholtz.P1S5Contact
import Helmholtz.P1S5Ordinary

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
The vertical Taylor polynomial has the same angular jet after
restriction to a moving real intercept. This avoids an extension of
the generator to nonreal momenta.
-/
noncomputable section
namespace Helmholtz.P1S5Partial
open Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1600000

def approx (F : Map) (J : ℕ) (p : ℝ) (z : ℝ × ℝ) :=
  ordinary J (fun i => vertical F i (z.1,p)) p z.2

variable {F : Map} {p t : ℝ} {J k : ℕ} {b : ℝ → ℝ}

theorem stable (hf : ContDiffAt ℝ k F (t,p)) : ∀ᶠ z in 𝓝 (t,p), ContDiffAt ℝ k F z :=
  hf.eventually (by simp)

theorem smooth_term (hf : ContDiffAt ℝ (2*J : ℕ) F (t,p)) (hk : k ≤ J) :
    ContDiffAt ℝ J (vertical F k) (t,p) :=
  smooth (hf.of_le (by exact_mod_cast (show J+k ≤ 2*J by omega)))

theorem smooth_approx (hf : ContDiffAt ℝ (2*J : ℕ) F (t,p)) :
    ContDiffAt ℝ J (approx F J p) (t,p) := by
  have ho : ContDiffAt ℝ J (fun z : ℝ × ℝ => (z.2:ℂ)) (t,p) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (t,p) contDiffAt_snd
  have ht : ContDiffAt ℝ J (fun z : ℝ × ℝ => (z.1,p)) (t,p) :=
    contDiffAt_fst.prodMk contDiffAt_const
  unfold approx ordinary
  apply ContDiffAt.sum
  intro i hi
  have hv := smooth_term hf (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  exact contDiffAt_const.mul ((ContDiffAt.comp (t,p) (g:=vertical F i) hv ht).mul
    ((ho.sub contDiffAt_const).pow i))

theorem vertical_diff {A B : Map} (ha : ContDiffAt ℝ k A (t,p))
    (hb : ContDiffAt ℝ k B (t,p)) :
    vertical (A-B) k (t,p) = vertical A k (t,p) - vertical B k (t,p) := by
  have ht : ContDiffAt ℝ k (fun u => (t,u)) p := contDiffAt_const.prodMk contDiffAt_id
  have hd : ContDiffAt ℝ k (A-B) (t,p) := ha.sub hb
  rw [← column hd,← column ha,← column hb]
  exact iteratedDeriv_sub (ContDiffAt.comp p (g:=A) ha ht) (ContDiffAt.comp p (g:=B) hb ht)

theorem contact_approx (hf : ContDiffAt ℝ (2*J : ℕ) F (t,p)) :
    Contact J t p (F-approx F J p) := by
  intro k hk
  have ht : ContinuousAt (fun u => (u,p)) t := by fun_prop
  filter_upwards [ht.eventually (stable hf)] with u hu
  have hf' : ContDiffAt ℝ (2*J : ℕ) F (u,p) := hu
  have ha : ContDiffAt ℝ k (approx F J p) (u,p) := (smooth_approx hf').of_le
    (by exact_mod_cast hk)
  rw [vertical_diff (hf'.of_le (by exact_mod_cast (show k ≤ 2*J by omega))) ha,← column ha]
  change vertical F k (u,p) - iteratedDeriv k
    (ordinary J (fun i => vertical F i (u,p)) p) p = 0
  rw [ordinary_jet hk,sub_self]

theorem graph_approx (hf : ContDiffAt ℝ (2*J : ℕ) F (t,b t))
    (hb : ContDiffAt ℝ J b t) (hk : k ≤ J) :
    iteratedDeriv k (fun u => F (u,b u)) t =
    iteratedDeriv k (fun u => approx F J (b t) (u,b u)) t := by
  have ha := smooth_approx hf
  have hm : ContDiffAt ℝ J F (t,b t) := hf.of_le (by exact_mod_cast (show J ≤ 2*J by omega))
  have hd : ContDiffAt ℝ J (F-approx F J (b t)) (t,b t) := hm.sub ha
  have ht : ContDiffAt ℝ J (fun u => (u,b u)) t := contDiffAt_id.prodMk hb
  have hv := along_graph hd hb (contact_approx hf) hk
  have h₁ : ContDiffAt ℝ k (fun u => F (u,b u)) t :=
    (ContDiffAt.comp t (g:=F) hm ht).of_le (by exact_mod_cast hk)
  have h₂ : ContDiffAt ℝ k (fun u => approx F J (b t) (u,b u)) t :=
    (ContDiffAt.comp t (g:=approx F J (b t)) ha ht).of_le (by exact_mod_cast hk)
  exact sub_eq_zero.mp ((iteratedDeriv_sub h₁ h₂).symm.trans hv)

#print axioms stable
#print axioms smooth_term
#print axioms smooth_approx
#print axioms vertical_diff
#print axioms contact_approx
#print axioms graph_approx
end Helmholtz.P1S5Partial
end
