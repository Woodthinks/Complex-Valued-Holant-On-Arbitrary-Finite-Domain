import Holant.MachineTables

/-! Size envelopes for rows and certified transition families. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum

def fieldSize (a b : ℕ) := 2*a+1+b
def recordsSize (n m : ℕ) := fieldSize n (n*(2*m+1))

namespace PolyCost
variable {X : Type} {u v w : X → ℕ}

theorem field (h : PolyCost u v) (g : PolyCost u w) :
    PolyCost u (fun x => fieldSize (v x) (w x)) :=
  ((((PolyCost.const u 2).mul h).add (.const u 1)).add g)

theorem array (h : PolyCost u v) (g : PolyCost u w) :
    PolyCost u (fun x => recordsSize (v x) (w x)) :=
  h.field (h.mul (((PolyCost.const u 2).mul g).add (.const u 1)))

end PolyCost

namespace Schema
variable (S : Schema) {d : ℕ}

theorem letters_le (h : S.width d) (i : S.I) : Fintype.card (S.D i) ≤ d := by
  have e : (S.L.values i).toFinset = Finset.univ := Finset.eq_univ_of_forall
    (fun t => List.mem_toFinset.mpr (S.L.full i t))
  rw [← Finset.card_univ,← e]
  exact (List.toFinset_card_le _).trans (h i).1

def span (d : ℕ) := Fintype.card S.I * (2*d+1)

def cert (c : Certificate S.D) : Word :=
  push (Tape.opt S.row c.seed) (Tape.array S.table c.maps)

def certSize (d m : ℕ) := fieldSize (S.span d + 1) (recordsSize m (S.entries.span d))

theorem cert_bound (h : S.width d) (c : Certificate S.D) {m : ℕ} (hm : c.maps.length ≤ m) :
    (S.cert c).length ≤ S.certSize d m := by
  rw [cert,push_length,certSize,fieldSize]
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    cases c.seed with
    | none => exact Nat.zero_le _
    | some t => exact Nat.succ_le_succ (S.row_bound h t)
  · exact Tape.array_bound _ _ hm (fun t _ => S.entries.row_bound (fun p => h p.1) t)

end Schema

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ} {c : ∀ x, Certificate (S x).D}

theorem Tape.seed (h : Tape enc (fun x => (S x).cert) c) :
    Tape enc (fun x => Tape.opt (S x).row) (fun x => (c x).seed) := h.build.fst

theorem Tape.maps (h : Tape enc (fun x => (S x).cert) c) :
    Tape enc (fun x => Tape.array (S x).table) (fun x => (c x).maps) := h.build.snd

theorem Catalogued.span (h : Catalogued enc S d) :
    PolyCost (fun x => (enc x).length) (fun x => (S x).span d) :=
  h.card.size.mul (.const _ _)

theorem Catalogued.certSize (h : Catalogued enc S d) {m : X → ℕ}
    (hm : PolyCost (fun x => (enc x).length) m) :
    PolyCost (fun x => (enc x).length) (fun x => (S x).certSize d (m x)) :=
  (h.span.add (.const _ 1)).field (hm.array h.entries.span)

theorem Tape.bindOption {A B : X → Type} {a : ∀ x, A x → Word} {b : ∀ x, B x → Word}
    {o : ∀ x, Option (A x)} (h : Tape enc (fun x => opt (a x)) o) {f : ∀ x, A x → Option (B x)}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) v →
      Tape code (fun y => opt (b (r y))) (fun y => f (r y) (v y))) :
    Tape enc (fun x => opt (b x)) (fun x => (o x).bind (f x)) := by
  apply (h.elimOption f (.none _ b) hf).cong
  intro x
  cases o x <;> rfl

end Holant.Oracle
