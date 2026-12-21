import Framework.Resolvent

/-! An unresolved choice requires a boundary at least as large as the branching input. At equality the only boundary words are the two constant words. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Late.Axis
open Letters Slots
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq D]
variable {S : Letters D I} (a : Axis S)

variable {a}
theorem Allows.triangle {m n : ℕ} {F : Alphabet D} {f : (Fin m → D) → ℂ}
    (h : a.Allows F n f) (x y z : Fin m → I)
    (p : S.read x f ≠ 0) (q : S.read y f ≠ 0) (t : S.read z f ≠ 0)
    (w : a.diff x y ≠ 0) : a.diff x z ≠ 0 ∨ a.diff z y ≠ 0 := by
  cases h with
  | old _ l => exact (w (l _ _ p q)).elim
  | new _ _ =>
    rcases (a.high_support _).mp t with rfl|rfl
    · rcases (a.high_support _).mp p with rfl|rfl
      · exact Or.inr w
      · rcases (a.high_support _).mp q with rfl|rfl <;>
          simp [diff,Axis.cost,a.ne,a.ne.symm,a.away.symm] at w
    · rcases (a.high_support _).mp q with rfl|rfl
      · simp [diff,Axis.cost,a.ne] at w
      · exact Or.inl w

variable {V E B L : Type} [Fintype V] [Fintype E] [DecidableEq E] [Fintype B]
variable {r : L → ℕ} (G : Wiring r V E B)
variable (f : (l : L) → (Fin (r l) → D) → ℂ)

def active (S : Letters D I) (x : Choice G (I := I)) := S.gates G f x*S.gains G x ≠ 0

def unresolved (a : Axis S) :=
  ∃ x y, active G f S x ∧ active G f S y ∧ ∃ w, a.diff (x w) (y w) ≠ 0

variable {G f} {F : Alphabet D} {n : ℕ}
variable (h : ∀ i, a.Allows F n (f i))

omit [Fintype B] [DecidableEq E] [DecidableEq D] [DecidableEq I] in
theorem at_vertex {x} (p : active G f S x) (w) :
    S.read (x w) (f (G.label w)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul p) w (Finset.mem_univ w)

include h

omit [DecidableEq E] in
theorem lower {x y} (p : active G f S x) (q : active G f S y)
    {w} (t : a.diff (x w) (y w) ≠ 0) :
    (n:ℤ) ≤ a.diff (outer G x) (outer G y) := by
  have l v := (h _).cost _ _ (at_vertex p v) (at_vertex q v)
  have b v (_ : v ∈ Finset.univ) : 0 ≤ a.diff (x v) (y v) :=
    (l v).elim (fun k => k.ge) (fun k => by rw [k];exact Int.natCast_nonneg _)
  rw [← balance a G x y (right_ne_zero_of_mul p) (right_ne_zero_of_mul q),← (l w).resolve_left t]
  exact Finset.single_le_sum b (Finset.mem_univ _)

omit [DecidableEq E] in
theorem wide (m : unresolved G f a) : n ≤ Fintype.card B := by
  obtain ⟨x,y,p,q,w,t⟩ := m
  exact_mod_cast (lower h p q t).trans (a.bound _ _)

omit [DecidableEq E] in
theorem only (m : unresolved G f a) (b : Fintype.card B ≤ n) {z} (t : active G f S z) :
    outer G z=(fun _ => a.u) ∨ outer G z=(fun _ => a.v) := by
  obtain ⟨x,y,p,q,w,r⟩ := m
  have k : (Fintype.card B:ℤ) ≤ n := by exact_mod_cast b
  rcases (h _).triangle _ _ _ (at_vertex p w) (at_vertex q w) (at_vertex t w) r with l|l
  · exact Or.inr (a.sharp (k.trans (lower h p t l))).2
  · exact Or.inl (a.sharp (k.trans (lower h t q l))).1

end Holant.Framework.Late.Axis
