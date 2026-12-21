import Helmholtz.P1S6JetSupport
import Helmholtz.P1S6EllipticSupport

/-! Lemma 6.3, lines 2513–2555. Class C. Combine the transport and elliptic hierarchies. All coefficients are explicitly constructed from a single background and oscillatory envelope. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter
open scoped Topology
variable (e : Fin 2 → E) {N b : ℝ}

omit [FiniteDimensional ℝ E] in
theorem C_zero (m : ℕ) (x : Phase E) (hx : pos x ∉ tsupport M.χ) :
    M.C e m N x = 0 := by
  have h : ∀ᶠ y in 𝓝 x, M.offShell N y = 0 := by
    filter_upwards [(pos (E:=E)).continuous.continuousAt.eventually
      (eventually_mem_set.mpr ((isClosed_tsupport M.χ).isOpen_compl.mem_nhds hx))] with y hy
    unfold offShell initialSource
    rw [(M.q_locally_zero hy N).1,zero_mul,sub_zero]
  unfold C quotient
  rw [M.elliptic_zero e m x h,mul_zero]

theorem C_support (bg : M.Background) (m j : ℕ) (x : Phase E)
    (h : iteratedFDeriv ℝ j (M.C e m N) x ≠ 0) :
    ‖pos x‖ ≤ 1/2 := by
  have he : pos x ∈ tsupport M.χ := by
    by_contra hh
    have hz : M.C e m N =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [(pos (E:=E)).continuous.continuousAt.eventually
        (eventually_mem_set.mpr ((isClosed_tsupport M.χ).isOpen_compl.mem_nhds hh))] with y hy
      exact M.C_zero e m y hy
    apply h
    rw [(hz.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
    cases j with
    | zero =>
      apply norm_eq_zero.mp
      rw [norm_iteratedFDeriv_zero,norm_zero]
    | succ j => rw [iteratedFDeriv_succ_const,Pi.zero_apply]
  exact (bg.inside _ he).1

theorem recover_Q (hn : 1 ≤ N) (adm : M.Admissible N b) (x : E × E) :
    M.p N (pin b x) * M.C e 0 N (pin b x) +
      (M.H N b (M.T lee e 0 N) x + M.R lee e 0 N (pin b x)) = M.Q N x.1 := by
  rw [M.elliptic_identity e hn,ellipticSource,M.recover_source lee e hn adm,
    offShell,sub_add_cancel]
  rfl

omit [FiniteDimensional ℝ E] in
theorem recover_cp (hn : 1 ≤ N) (n : ℕ) (x : Phase E) :
    M.p N x * M.C e (n+1) N x +
      ∑ j : Fin (n+1), M.cp e (n+1-j.val) N (M.C e j.val N) x = 0 := by
  rw [M.elliptic_identity e hn,ellipticSource]
  exact neg_add_cancel _

#print axioms C_zero
#print axioms C_support
#print axioms recover_Q
#print axioms recover_cp
end Model
end Helmholtz.Instability.P1Flow

