import Framework.SameWiring

/-! Adjoining arbitrarily many nullary unit vertices. They carry no data ends, so the slot bijection and every contraction are preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans
open Structure

variable {I V E D : Type} {r : I → ℕ} {l : V → I}

def degree (r : I → ℕ) : Option I → ℕ
  | some i => r i
  | none => 0

def raw (f : (i : I) → Tensor D (r i)) : (i : Option I) → Tensor D (degree r i)
  | some i => f i
  | none => fun _ => 1

variable (J : Type)
def extra (l : V → I) : V ⊕ J → Option I := Sum.elim (some ∘ l) (fun _ => none)

def old (r : I → ℕ) (l : V → I) : Slots r l ≃ Slots (degree r) (extra J l) :=
  Equiv.ofBijective (fun x => ⟨Sum.inl x.1,x.2⟩) (by
    constructor
    · rintro ⟨v,i⟩ ⟨w,j⟩ h
      have t : v=w := Sum.inl.inj (congrArg Sigma.fst h)
      subst w
      have k := (Sigma.mk.inj h).2
      exact congrArg (Sigma.mk v) (eq_of_heq k)
    rintro ⟨v,i⟩
    cases v with
    | inl v => exact ⟨⟨v,i⟩,rfl⟩
    | inr j => exact Fin.elim0 i)

def augment (p : Layout r l E) : Layout (degree r) (extra J l) E := (old J r l).symm.trans p

theorem augmented (p : Layout r l E) (u : Slots r l) :
    augment J p (old J r l u)=p u := by simp [augment]

theorem remains (p : Layout r l E) {s : V → Bool} (h : Colored p s) (b : J → Bool) :
    Colored (augment J p) (Sum.elim s b) := by
  intro i
  obtain ⟨u,rfl⟩ := (old J r l).surjective i
  rw [augmented]
  exact h _

theorem augment_eval [Fintype J] [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]
    (p : Layout r l E) (f : (i : I) → Tensor D (r i)) :
    (wiring (augment J p)).eval (raw f) Empty.elim=(wiring p).eval f Empty.elim := by
  apply Finset.sum_congr rfl
  intro z _
  rw [Wiring.term,Fintype.prod_sum_type]
  have k (j : J) : raw f (extra J l (.inr j))
      ((wiring (augment J p)).port z Empty.elim (.inr j))=1 := rfl
  erw [Finset.prod_eq_one (s := Finset.univ) (fun j _ => k j),mul_one]
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (f (l v))
  funext i
  exact congrArg (fun x : E × Bool => z x.1) (augmented J p ⟨v,i⟩)

end Holant.Framework.Plans
