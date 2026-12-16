import Holant.ChannelTap

/-!
# Classical closure inside a typed cone

The algebraic cone is used only to propagate gate identities. Observation
of labels is realized by conditional products and a trace. In particular
a matrix-unit basis for a multiplicity space is unnecessary.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}


variable {ι : Type} {β : ι → Type} {a : Tag β X} {b : Tag β Y} {c : Tag β Z}
variable {Γ : TypedReturns β}

namespace TypedReturns

def Closed (Γ : TypedReturns β) : Prop :=
  ∀ {X : Type} [Fintype X] (a : Tag β X) (M : Op X),
    tab M ∈ cone (tab '' Γ.gates a) → M ∈ Γ.gates a

theorem Closed.hull_powers [Fintype X] [DecidableEq X] (h : Γ.Closed) {M N : Op X}
    (hm : M ∈ Γ.gates a)
    (he : tab N ∈ hull (Set.range fun n : ℕ => tab (M ^ (n+1)))) :
    N ∈ Γ.gates a := by
  apply h a N
  apply hull_mono _ he
  rintro _ ⟨n,rfl⟩
  have hh (k : ℕ) : M ^ k ∈ Γ.gates a := by
    induction k with
    | zero => rw [pow_zero]; exact Γ.one
    | succ k ih => rw [pow_succ]; exact Γ.mul _ ih _ hm
  exact ⟨1,_,⟨_,hh (n+1),rfl⟩,one_smul ℂ _⟩

theorem Closed.inverse [Fintype X] [DecidableEq X] (h : Γ.Closed) {M : Op X}
    (hm : M ∈ Γ.gates a) (hu : IsUnit M) : M⁻¹ ∈ Γ.gates a :=
  h.hull_powers hm (Register.inverse_hull hu)

theorem firstThird_mem [DecidableEq Y] (b : Tag β Y)
    {M : Op (X × Z)} (hm : M ∈ Γ.gates (a.pair c)) :
    firstThird Y M ∈ Γ.gates ((a.pair b).pair c) :=
  Γ.order (across_layout a b c) _ (Γ.pair _ hm _ Γ.one)

theorem lastTwo_mem [DecidableEq X] (a : Tag β X)
    {M : Op (Y × Z)} (hm : M ∈ Γ.gates (b.pair c)) :
    lastTwo X M ∈ Γ.gates ((a.pair b).pair c) :=
  Γ.order (.assoc a b c) _ (Γ.pair _ Γ.one _ hm)

end TypedReturns

end Holant.Channel.Mixing

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {I : Type} [Fintype I] [DecidableEq I]
variable {ι : Type} {β : ι → Type}
variable {a : Mixing.Tag β X} {b : Mixing.Tag β Y} {c : Mixing.Tag β Y}
variable {Γ : Mixing.TypedReturns β}
variable [Fintype X] [DecidableEq X] {F : I → Op X}

structure RegisterWire (Γ : Mixing.TypedReturns β) (a : Mixing.Tag β X) (F : I → Op X) : Prop where
  closed : Γ.Closed
  resolution : Resolution F
  equality : control F F ∈ Γ.gates (a.pair a)

variable (H : RegisterWire Γ a F)

include H

omit [DecidableEq I] in
theorem RegisterWire.correction_mem : correction F ∈ Γ.gates a := by
  rw [H.resolution.correction_eq]
  exact Mixing.TypedReturns.Closed.inverse H.closed (Γ.trace _ H.equality) H.resolution.correction_unit

def RegisterWire.supply (H : RegisterWire Γ a F) : Supply I where
  gates := {A | table F A ∈ Γ.gates (a.pair a)}
  one := by rw [Set.mem_ofPred_eq,table_one]; exact H.equality
  adj := by
    intro A hA
    change table F A ∈ Γ.gates _ at hA
    change table F Aᴴ ∈ Γ.gates _
    rw [H.resolution.table_adjoint,table_transpose]
    exact Γ.adj _ (Γ.order (.swap a a) _ hA)
  trans := by
    intro A hA
    change table F Aᵀ ∈ Γ.gates _
    rw [table_transpose]
    exact Γ.order (.swap a a) _ hA
  copy := by
    intro A B hA hB
    change table F (A ⊙ B) ∈ Γ.gates _
    rw [H.resolution.table_hadamard]
    exact Γ.mul _ hA _ hB
  mul := by
    intro A B hA hB
    change table F (A * B) ∈ Γ.gates _
    have ht : table F Bᵀ ∈ Γ.gates (a.pair a) := by
      rw [table_transpose]
      exact Γ.order (.swap a a) _ hB
    rw [H.resolution.table_mul]
    exact Γ.trace _ (Γ.mul _ (Γ.mul _ (Mixing.TypedReturns.firstThird_mem a
      (a := a) (c := a) (Γ := Γ) (M := table F A) hA)
        _ (Γ.pair _ Γ.one _ H.correction_mem))
      _ (Mixing.TypedReturns.lastTwo_mem a ht))

variable [Fintype Y] [DecidableEq Y]

omit H [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq I] in
theorem first_slot {P : I → Op Y} (c : Mixing.Tag β Y)
    (h : control F P ∈ Γ.gates (a.pair b)) :
    control F (fstSlot P) ∈ Γ.gates (a.pair (b.pair c)) := by
  rw [control_fst]
  exact Γ.order (.inverse (.assoc a b c)) _ (Γ.pair _ h _ Γ.one)

omit H [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq I] in
theorem second_slot {P : I → Op Y} (c : Mixing.Tag β Y)
    (h : control F P ∈ Γ.gates (a.pair b)) :
    control F (sndSlot P) ∈ Γ.gates (a.pair (c.pair b)) := by
  rw [control_snd]
  exact Γ.order (.parallel (.same a) (.swap c b)) _ (first_slot c h)

omit H [DecidableEq Y] [DecidableEq I] in
theorem measure_mem {P Q : I → Op Y} {M : Op Y}
    (hp : control F P ∈ Γ.gates (a.pair b)) (hq : control F Q ∈ Γ.gates (a.pair b))
    (hm : M ∈ Γ.gates b) : measure F P Q M ∈ Γ.gates ((a.pair a).pair b) :=
  Γ.mul _ (Γ.mul _ (Mixing.TypedReturns.firstThird_mem a hp) _ (Γ.pair _ Γ.one _ hm))
    _ (Mixing.TypedReturns.lastTwo_mem a hq)

omit [DecidableEq Y] in
theorem RegisterWire.cross_mem {P : I → Op Y} {M N : Op Y}
    (hp : control F P ∈ Γ.gates (a.pair b)) (hm : M ∈ Γ.gates b) (hn : N ∈ Γ.gates b) :
    cross P M N ∈ H.supply.gates := by
  change table F (cross P M N) ∈ Γ.gates _
  rw [H.resolution.cross_eq]
  exact Γ.trace _ (Γ.mul _ (Γ.adj _ (measure_mem hp hp hm)) _ (measure_mem hp hp hn))

theorem RegisterWire.sample_mem {P Q : I → Op Y} {M : Op (Y × Y)}
    (hp : control F P ∈ Γ.gates (a.pair b)) (hq : control F Q ∈ Γ.gates (a.pair c))
    (hm : M ∈ Γ.gates (b.pair c)) :
    Matrix.of (fun i j => trace (Mᴴ * (P i ⊗ₖ Q j) * M)) ∈ H.supply.gates := by
  change table F _ ∈ Γ.gates _
  rw [H.resolution.sample]
  exact Γ.trace _ (Γ.mul _ (Γ.mul _ (Γ.mul _ (Γ.pair _ Γ.one _ (Γ.adj _ hm))
    _ (Mixing.TypedReturns.firstThird_mem a (first_slot c hp)))
    _ (Mixing.TypedReturns.lastTwo_mem a (second_slot b hq))) _ (Γ.pair _ Γ.one _ hm))

end Holant.Channel.Register