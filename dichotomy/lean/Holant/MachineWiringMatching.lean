import Holant.MachineWiring

/-!
# Reindexing positions of an arbitrary oriented matching

Vertices, ports and edges are independent finite types. Local alphabets
may be carried by different types on the two ends of an edge. The
position maps supply their identifications with the common alphabet.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.Matching
open Matrix
variable {V E k : Type} {I : V → Type} {A : ∀ v, I v → Type} {D : E → Type}
  (p : (Σ v, I v) ≃ (Σ _ : E, Bool))
  (u : ∀ v i, A v i ≃ D (p ⟨v,i⟩).1)

abbrev States (A : ∀ v, I v → Type) := ∀ v i, A v i

def row (x : ∀ e, D e) : States A :=
  fun v i => (u v i).symm (x (p ⟨v,i⟩).1)

def endpoints : States A ≃ (∀ e, Bool → D e) :=
  (Equiv.piCongrRight fun v => Equiv.piCongrRight (u v)).trans
    (((Equiv.piCurry (fun e (_ : Bool) => D e)).symm.trans
      (Equiv.piCongrLeft' (fun q : Σ _ : E, Bool => D q.1) p.symm)).trans
        (Equiv.piCurry (fun v i => D (p ⟨v,i⟩).1))).symm

theorem matching (x : ∀ e, D e) :
    endpoints p u (row p u x) = fun e _ => x e := by
  apply (endpoints p u).eq_symm_apply.mp
  rfl

theorem slot (x : States A) (v : V) (i : I v) :
    endpoints p u x (p ⟨v,i⟩).1 (p ⟨v,i⟩).2 = u v i (x v i) := by
  have h := congrFun (congrFun ((endpoints p u).symm_apply_apply x) v) i
  exact (u v i).symm_apply_eq.mp h

theorem inj : Function.Injective (row p u) := by
  intro x y h
  have he := congrArg (endpoints p u) h
  rw [matching,matching] at he
  exact funext fun e => congrFun (congrFun he e) false

theorem full (z : States A)
    (h : ∀ e, endpoints p u z e true = endpoints p u z e false) :
    z ∈ Set.range (row p u) := by
  refine ⟨fun e => endpoints p u z e false,(endpoints p u).injective ?_⟩
  rw [matching]
  funext e b
  cases b with
  | true => exact (h e).symm
  | false => rfl

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [∀ v i, Fintype (A v i)] [Fintype E] [DecidableEq E] [∀ e, Fintype (D e)]
  [∀ e, DecidableEq (D e)] [CommSemiring k]

theorem filter (f : States A → k) :
    (∑ z, f z * ∏ e, if endpoints p u z e true = endpoints p u z e false then (1 : k) else 0) =
      ∑ x, f (row p u x) := by
  symm
  refine Fintype.sum_of_injective _ (inj p u) _ _ ?_ ?_
  · intro z hz
    have bad : ∃ e, endpoints p u z e true ≠ endpoints p u z e false := by
      by_contra! h
      exact hz (full p u z h)
    obtain ⟨e,he⟩ := bad
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he),mul_zero]
  · intro x
    simp [matching]

end Holant.Quadratic.Mixed.Matching
