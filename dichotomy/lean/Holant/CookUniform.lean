import Holant.CookPadding

/-!
# Simultaneous substitution of arbitrary fixed shapes

The source language can be infinite. A finite request for realized
gates uses finitely many shapes. Padding up to the largest site count
makes the per-colour wire counts equal by conservation of ports.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle
open scoped Classical

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
variable {A B : Bundle C} {S : Set (Gate A D)} {ε : Bool} {ok : Answer → Prop}

theorem eventually_uniform (one : 1 ∈ S) {M : Gate B D} (h : M ∈ realized B S) :
    ∃ m : ℕ, ∀ n ≥ m, M ∈ scaled (blocks B (reserve A B n) (Fin n) S) := by
  obtain ⟨W,hW,E,j,hj,rfl⟩ := h
  refine ⟨Fintype.card W,?_⟩
  intro n le
  let U := Fin (n - Fintype.card W)
  let k := Block.pad U j
  have card : Fintype.card (W ⊕ U) = n := by
    simp [U,Nat.add_sub_of_le le]
  let d : W ⊕ U ≃ Fin n := Fintype.equivOfCardEq (by rw [card,Fintype.card_fin])
  obtain ⟨f⟩ := Block.reserve_match n card k.entry
  let a := Fintype.card (State (A.many U) D)
  apply scaled_of_multiple (a := (a : ℂ)) (by exact isAlgebraic_natCast _)
    (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := State (A.many U) D)).ne')
  refine ⟨k.reindex d f,?_,(k.reindex_value d f id).trans (j.pad_value U)⟩
  intro i
  change Sum.elim j.label (fun _ : U => (1 : Gate A D)) (d.symm i) ∈ S
  cases d.symm i with
  | inl w => exact hj w
  | inr _ => exact one

theorem FiniteSupply.realized (s : FiniteSupply ε ok S) (one : 1 ∈ S) :
    FiniteSupply ε ok (Directed.realized B S) := by
  intro U fin sub
  let : Fintype U := fin.fintype
  choose m hm using fun i : U => eventually_uniform one (sub i.property)
  let n := (Finset.univ.sup m) + 1
  let : NeZero n := ⟨Nat.succ_ne_zero _⟩
  apply (s.blocks (B := B) (E := reserve A B n) (W := Fin n)).scale U fin
  intro M h
  exact hm ⟨M,h⟩ n (Nat.le_succ_of_le (Finset.le_sup (f := m) (Finset.mem_univ _)))

theorem FiniteSupply.insert_one (s : FiniteSupply ε ok S) (one : 1 ∈ S)
    (h : ∀ c, Nonempty (A.port c)) :
    FiniteSupply ε ok (insert 1 (Directed.realized B S)) := by
  apply (s.realized (B := B) one).scale.restrict
  rintro _ (rfl|mem)
  · obtain ⟨n,hn,p⟩ := identity_multiple B one h
    exact scaled_of_multiple (isAlgebraic_natCast _) (Nat.cast_ne_zero.mpr hn.ne') p
  · exact scaled_mem mem

end Holant.Cook.Directed
