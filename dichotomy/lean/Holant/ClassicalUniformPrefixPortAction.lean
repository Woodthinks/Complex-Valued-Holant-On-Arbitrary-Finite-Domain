import Holant.ClassicalPacketAction
import Holant.ClassicalAlong

/-! Splitting off the physical port of a slot factors every slot action
through the same tensor of the remaining occupied sector projectors. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Pauli.Slot.Array
open Matrix Channel Change
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {H : Type} [Fintype H] [DecidableEq H] {B J : H → Type}
  [∀ t,Fintype (B t)] [∀ t,DecidableEq (B t)] [∀ t,Nonempty (B t)]
  {E : ∀ t,J t → Op (B t)} (L : ∀ t,Grid (E t)) (a : Config J)


def portSplit (B : H → Type) [∀ t,Nonempty (B t)] (i : H) :=
  (Bundle.one B i).split (Bundle.view B {i}ᶜ) rfl

omit [(t : H) → Fintype (B t)] [(t : H) → DecidableEq (B t)] in
theorem split_port_kron (T : ∀ i, Op (B i)) (i : H) :
    (kron T).submatrix (portSplit B i).symm (portSplit B i).symm =
      T i ⊗ₖ Along.slice T {i}ᶜ := by
  ext x y
  obtain ⟨u,rfl⟩ := (portSplit B i).surjective x
  obtain ⟨v,rfl⟩ := (portSplit B i).surjective y
  rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Matrix.kronecker_apply]
  change (∏ k,T k (u k) (v k)) = T i (u i) (v i) *
      (∏ k : ↥(({i} : Finset H)ᶜ),T k (u k) (v k))
  rw [Finset.prod_coe_sort (f := fun k => T k (u k) (v k)),
    show ({i} : Finset H)ᶜ = Finset.univ.erase i by ext; simp]
  exact (Finset.mul_prod_erase Finset.univ (fun k => T k (u k) (v k)) (Finset.mem_univ i)).symm

omit [(t : H) → DecidableEq (B t)] in
theorem port_action_family (M : ∀ k, Op (Row L a k)) (i : H) (j : (L i).I) :
    (Slot.action (Slot.chart (Array.chart L a) ⟨i,j⟩) (M ⟨i,j⟩)).submatrix
        (portSplit B i).symm (portSplit B i).symm =
      Slot.action ((L i).position j (a i)) (M ⟨i,j⟩) ⊗ₖ
        Along.slice (fun k => E k (a k)) {i}ᶜ := by
  let T := fun k => expand ((L k).V (a k)) (kron (X := (L k).T (a k)) (Y := (L k).T (a k))
    (fun t => select M {⟨i,j⟩} ⟨k,t⟩))
  rw [Hilbert.one_action (Array.chart L a) M,expand_kron]
  rw [split_port_kron T i]
  have home : T i = Slot.action ((L i).position j (a i)) (M ⟨i,j⟩) := by
    let F : ∀ t, Op ((L i).T (a i) t) := fun t => M ⟨i,t⟩
    rw [Grid.position,Hilbert.one_action _ F j]
    refine congrArg (expand _) (congrArg kron ?_)
    funext t
    simp [F,select]
  have away : Along.slice T {i}ᶜ = Along.slice (fun k => E k (a k)) {i}ᶜ := by
    apply congrArg kron
    funext z
    obtain ⟨k,hk⟩ := z
    have ne : k ≠ i := by simpa using hk
    have ignored : (fun t : (L k).I => select M {⟨i,j⟩} ⟨k,t⟩) =
        (fun t => (1 : Op ((L k).T (a k) t))) := by
      funext t
      have neq : (⟨k,t⟩ : Positions L) ≠ ⟨i,j⟩ := fun h => ne (congrArg Sigma.fst h)
      simp [select,neq]
    change T k = E k (a k)
    unfold T
    rw [ignored,kron_one,expand,Matrix.mul_one,(L k).supp]
  rw [home,away]

omit [(t : H) → DecidableEq (B t)] in
theorem port_action (i : H) (j : (L i).I) (A : Op ((L i).T (a i) j)) :
    (Slot.action (Slot.chart (Array.chart L a) ⟨i,j⟩) A).submatrix
        (portSplit B i).symm (portSplit B i).symm =
      Slot.action ((L i).position j (a i)) A ⊗ₖ
        Along.slice (fun k => E k (a k)) {i}ᶜ := by
  let M : ∀ k, Op (Row L a k) := Function.update (fun _ => 1) ⟨i,j⟩ A
  simpa only [M,Function.update_self] using port_action_family L a M i j

end Holant.Pauli.Slot.Array
