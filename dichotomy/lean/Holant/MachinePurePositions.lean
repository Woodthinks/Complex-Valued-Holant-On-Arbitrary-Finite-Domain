import Holant.MachinePureMatching

/-!
# Splitting each slot assignment

The restriction to the free positions and the ordered pair alphabet
constitute a bijective change of coordinates, with no omitted degree
of freedom. Resetting one pair fixes all other symbols.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Ready
open Bundle
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} (h : Ready f)

abbrev Loose (i : h.Alone) := D i.val
abbrev Joint (p : h.Pairs) := D p.val.1 × D p.val.2

def alone (x : Config D) : Config h.Loose := fun i => x i.val
def wired (x : Config D) : Config h.Joint := fun p => (x p.val.1,x p.val.2)

def joined (x : Config h.Loose) (y : Config h.Joint) : Config D :=
  Equiv.piCongrLeft D h.slots (fun q => match q with
    | .inl i => x i
    | .inr (p,false) => (y p).1
    | .inr (p,true) => (y p).2)

theorem joined_alone (x : Config h.Loose) (y : Config h.Joint) (i : h.Alone) :
    h.joined x y i.val = x i := by
  change h.joined x y (h.slots (.inl i)) = _
  rw [joined,Equiv.piCongrLeft_apply_apply]

theorem joined_first (x : Config h.Loose) (y : Config h.Joint) (p : h.Pairs) :
    h.joined x y p.val.1 = (y p).1 := by
  change h.joined x y (h.slots (.inr (p,false))) = _
  rw [joined,Equiv.piCongrLeft_apply_apply]

theorem joined_last (x : Config h.Loose) (y : Config h.Joint) (p : h.Pairs) :
    h.joined x y p.val.2 = (y p).2 := by
  change h.joined x y (h.slots (.inr (p,true))) = _
  rw [joined,Equiv.piCongrLeft_apply_apply]

theorem restore (a : Config D) : h.joined (h.alone a) (h.wired a) = a := by
  funext i
  obtain ⟨q,rfl⟩ := h.slots.surjective i
  rcases q with z|⟨p,_|_⟩
  · exact h.joined_alone _ _ z
  · exact h.joined_first _ _ p
  · exact h.joined_last _ _ p

def separate : Config D ≃ Config h.Loose × Config h.Joint where
  toFun a := (h.alone a,h.wired a)
  invFun a := h.joined a.1 a.2
  left_inv := h.restore
  right_inv := fun _ => Prod.ext (funext (h.joined_alone _ _))
    (funext fun p => Prod.ext (h.joined_first _ _ p) (h.joined_last _ _ p))

theorem outside {p : h.Pairs} (x : Config h.Loose)
    {y z : Config h.Joint} (he : ∀ q, q ≠ p → y q = z q) :
    (view D ({p.val.1,p.val.2}ᶜ)).read (h.joined x y) =
      (view D ({p.val.1,p.val.2}ᶜ)).read (h.joined x z) := by
  rw [Bundle.eq]
  intro i hi
  obtain ⟨q,rfl⟩ := h.slots.surjective i
  rcases q with a|⟨q,_|_⟩
  · exact (h.joined_alone _ _ a).trans (h.joined_alone _ _ a).symm
  · have hn : q ≠ p := by
      rintro rfl
      exact Finset.mem_compl.mp hi (Finset.mem_insert_self _ _)
    exact (h.joined_first _ _ q).trans ((congrArg Prod.fst (he q hn)).trans
      (h.joined_first _ _ q).symm)
  · have hn : q ≠ p := by
      rintro rfl
      exact Finset.mem_compl.mp hi (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact (h.joined_last _ _ q).trans ((congrArg Prod.snd (he q hn)).trans
      (h.joined_last _ _ q).symm)

end Holant.Pauli.Change.Ready
