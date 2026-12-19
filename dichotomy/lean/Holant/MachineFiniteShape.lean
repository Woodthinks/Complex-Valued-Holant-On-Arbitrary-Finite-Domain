import Holant.MachineFiniteArray

/-!
# Enumeration of a heterogeneous assignment set

At a site with n slots and slot lengths m, a row is encoded by
the canonical index of the product of the finite ordinals m(i).
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
variable {X Y : Type} {enc : X → Word} {code : Y → Word}
  {n : X → ℕ} {m : ∀ x, Fin (n x) → ℕ}
  {A : ∀ x, Fin (n x) → Type} {r d : ℕ}

abbrev Sizes := Σ n : ℕ, Fin n → ℕ

structure ShapeRead (enc : X → Word) (r d : ℕ) {n : X → ℕ}
    (m : ∀ x, Fin (n x) → ℕ) : Prop where
  arity : Counts enc n
  short : ∀ x, n x ≤ r
  bound : ∀ x i, m x i ≤ d
  value : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (n (t y))),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => m (t y) (i y))

namespace ShapeRead
variable (h : ShapeRead enc r d m)
include h

theorem read (t : Y → X) (ht : Computes code (fun y => enc (t y))) :
    ShapeRead code r d (fun y => m (t y)) where
  arity := h.arity.read _ ht
  short _ := h.short _
  bound _ := h.bound _
  value q i hq hi := h.value (t ∘ q) i (ht.read _ hq) hi

theorem visible : Known false (fun _ => True) enc (fun x => (⟨n x,m x⟩ : Sizes)) := by
  let padded := fun x (i : Fin r) => if b : i.val < n x then m x ⟨i.val,b⟩ else 0
  have a : Known false (fun _ => True) enc padded := by
    apply Known.tuple
    intro i
    apply Known.cases _ ((Unary.const _ i.val).lt h.arity)
    · let Z := {x // i.val < n x}
      have q := h.value Subtype.val (fun z : Z => ⟨i.val,z.property⟩) (.identity _) (.const _ i.val)
      exact (q.limited (a := d) (fun _ => h.bound _ _)).cong
        (fun z => by simp [padded,z.property])
    exact (Known.const _ 0).cong (fun z => by simp [padded,z.property])
  let unpack := fun a (b : Fin r → ℕ) =>
    (⟨a,fun j => if v : j.val < r then b ⟨j.val,v⟩ else 0⟩ : Sizes)
  refine ((h.arity.limited h.short).map₂ a unpack).cong (fun x => ?_)
  apply congrArg (Sigma.mk (β := fun n => Fin n → ℕ) (n x))
  funext i
  simp [padded,i.isLt.trans_le (h.short x)]

end ShapeRead
end Holant.Oracle
