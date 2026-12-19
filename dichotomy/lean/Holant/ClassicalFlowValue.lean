import Holant.ClassicalFlowPeer

/-!
# Balance of raw marginal charges on every wire
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace Flow
open Matrix Channel Conditional

variable {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)

theorem trace_mirror (A : Op X) : trace (mirror e A) = trace A := by
  unfold trace
  exact e.symm.sum_comp (fun x => A x x)

theorem pairing (A : Op X) (B : Op Y) :
    trace (mirror e A * B) = trace (A * mirror e.symm B) := by
  have h := (Equiv.prodCongr e e).sum_comp (fun xy =>
    mirror e A xy.1 xy.2 * B xy.2 xy.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [← h,Finset.sum_comm]
  simp [mirror]

end Flow

namespace Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly
open scoped Kronecker Classical ComplexOrder MatrixOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection}


def charge (W : N.Selection) (x : W.Point) : ℂ :=
  trace ((W.item x.1).E x.2.1 * N.rho x.1) / trace (N.rho x.1)

theorem wire_charge (t : N.Sources) (u : (W.item t.val).Point) :
    W.charge ⟨N.σ t.val,Profile.flip t (W.dual t) u⟩ = W.charge ⟨t.val,u⟩ := by
  let p := t.val
  let e := N.e p
  obtain ⟨c,hc,h⟩ := N.balanced p
  change mirror e.symm (N.rho (N.σ p)) = c • N.rho p at h
  have hv (U : N.Profile (N.σ t.val)) (he : U = (W.item t.val).reverse (t := t)) :
      U.E (Profile.flip t he u).1 = mirror e ((W.item p).E u.1) := by subst U; rfl
  change trace ((W.item (N.σ t.val)).E _ * N.rho (N.σ p)) / trace (N.rho (N.σ p)) = _
  rw [hv _ (W.dual t),Flow.pairing,← Flow.trace_mirror e.symm (N.rho (N.σ p)),h,
    Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ hc]
  rfl

theorem Wire.balance {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (e : W.Wire x y M) : W.charge y = W.charge x := by
  cases e with
  | forward t u => exact wire_charge t u
  | backward t u => exact (wire_charge t u).symm

theorem balance (x : W.Point) : W.charge (W.peer x) = W.charge x :=
  (to_peer x).elim fun _ e => e.balance

variable [∀ p, DecidableEq (B p)]

def branchCharge (W : N.Selection) (v : V) (a : W.LabelsAt v) : ℂ :=
  Flow.mass (Conditional.project (W.E v) (N.ket v) a) / Flow.mass (N.ket v)

theorem branch_formula (v : V) (t : I v) (j : (W.item ⟨v,t⟩).J) (i : (W.item ⟨v,t⟩).L.I) :
    W.charge ⟨⟨v,t⟩,j,i⟩ =
      ∑ a : W.LabelsAt v, if a t = j then W.branchCharge v a else 0 := by
  have hs (u : I v) :
      (∑ k, W.E v u k) * N.rho ⟨v,u⟩ = N.rho ⟨v,u⟩ := by
    rw [(W.item ⟨v,u⟩).panel.total]
    exact (N.supports_rho ⟨v,u⟩).fixed
  have he := Flow.split (N.ket v) (E := W.E v)
    (fun u => (W.item ⟨v,u⟩).panel.sectors) hs t j
  change trace (W.E v t j * reduced (N.ket v) (Change.Bundle.one (Local I B v) t)) /
    trace (reduced (N.ket v) (Change.Bundle.one (Local I B v) t)) = _
  rw [he,Flow.trace_mass,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a t = j <;> simp [h,branchCharge]

end Sites.Selection

end Holant.Pauli

