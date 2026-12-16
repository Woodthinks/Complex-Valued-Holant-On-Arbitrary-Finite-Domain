import Holant.ChannelPinSite

/-!
# A doubled network before the internal contractions

The product runs over the original vertices. Each factor has exactly
the ordered positions of its own label, including the identity sites.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Pins

open Matrix Cook.Directed Cook.Directed.Bundle
open scoped Kronecker

variable {D I J F X Y : Type}

variable {n : ℕ}

def first (A : Fin (n+1) → Type) :
    (A 0 ⊕ Σ i : Fin n, A i.succ) ≃ (Σ i, A i) where
  toFun x := Sum.elim (fun a => ⟨0,a⟩) (fun a => ⟨a.1.succ,a.2⟩) x
  invFun x :=
    Fin.cases (motive := fun i => A i → (A 0 ⊕ Σ j : Fin n, A j.succ))
      Sum.inl (fun j a => Sum.inr ⟨j,a⟩) x.1 x.2
  left_inv := by
    rintro (_|⟨i,a⟩)
    · rfl
    · simp
  right_inv := by
    rintro ⟨i,a⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ j => simp

variable [Fintype D] [DecidableEq D] [Nonempty D] {T : Four D}

theorem empty [Fintype I] [DecidableEq I] [IsEmpty I] (T : Four D) (p : I → Port) :
    Allowed T p (fun _ => 1) := by
  have he : gram (fun _ : I → D => (1 : ℂ)) = 1 := by
    ext x y
    simp [gram,Matrix.one_apply,Subsingleton.elim x y]
  rw [Allowed,he]
  exact Placement.allows_one (start_one T) (fun _ => ⟨()⟩)

abbrev Flags (l : Fin n → Directed.Site) := Σ v, Fin (Directed.arity (l v))

def colors (l : Fin n → Directed.Site) (i : Flags l) := Directed.color (l i.1) i.2

def product (T : Four D) (l : Fin n → Directed.Site) (x : Flags l → D) : ℂ :=
  ∏ v, Directed.weight T (l v) (fun i => x ⟨v,i⟩)

theorem vertices (hb : Directed.Balanced T) (l : Fin n → Directed.Site) :
    Allowed T (colors l) (product T l) := by
  induction n with
  | zero =>
    have he : product T l = (fun _ => 1) := by funext x; simp [product]
    rw [he]
    exact empty _ _
  | succ n ih =>
    let A := fun v => Fin (Directed.arity (l v))
    have e : ∀ i, colors l (first A i) =
        Sum.elim (Directed.color (l 0)) (colors (fun v : Fin n => l v.succ)) i := by
      rintro (_|⟨i,a⟩) <;> rfl
    have h := ((vertex hb (l 0)).join (ih (fun v => l v.succ))).rename (colors l) (first A) e
    convert h using 1
    funext x
    rw [product,Fin.prod_univ_succ]
    rfl

end Holant.Channel.Pins
