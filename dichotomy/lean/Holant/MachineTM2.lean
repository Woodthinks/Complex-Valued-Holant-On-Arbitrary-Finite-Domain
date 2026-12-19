import Holant.MachineBuilds
import Mathlib.Computability.TuringMachine.Computable

/-!
# Adapting Boolean-stack TM2 routines to the Holant machine

Every subtree of a machine statement is a control location. A pop
inspects the top bit and then uses a separate location to drop it.
The finite local state is part of the control. This translation works
inside a subroutine on fresh stacks.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.TM
open Turing
open scoped Classical
variable {K L S : Type} [Fintype L]

abbrev Command (K L S : Type) := TM2.Stmt (fun _ : K => Bool) L S
abbrev Config (K L S : Type) := TM2.Cfg (fun _ : K => Bool) L S

def scope (p : L → Command K L S) : Finset (Command K L S) :=
  Finset.univ.biUnion fun l => TM2.stmts₁ (p l)

theorem root (p : L → Command K L S) (l : L) : p l ∈ scope p :=
  Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,TM2.stmts₁_self⟩

theorem child {p : L → Command K L S} {a b : Command K L S}
    (h : a ∈ scope p) (g : b ∈ TM2.stmts₁ a) : b ∈ scope p := by
  obtain ⟨l,hl,e⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨l,hl,TM2.stmts₁_trans e g⟩

variable (p : L → Command K L S)
abbrev Label := (↥(scope p) × S) ⊕ (K × Option (↥(scope p) × S))

def state (q : Command K L S) (v : S) : Option (↥(scope p) × S) :=
  if h : q ∈ scope p then some (⟨q,h⟩,v) else none

def loc (q : Command K L S) (v : S) : Option (Label p) :=
  (state p q v).map Sum.inl

def target (c : Config K L S) : Option (Label p) := c.l.bind fun l => loc p (p l) c.var

variable {ε : Bool} (r : K → ℕ)
def code : Label p → Op ε (Option (Label p))
  | .inr (i,y) => .pop (r i) (y.map Sum.inl)
  | .inl (⟨q,_⟩,v) =>
    match q with
    | .push i f a => .push (r i) (f v) (loc p a v)
    | .peek i f a => .test (r i) (fun b => loc p a (f v b))
    | .pop i f a => .test (r i) (fun b => some (.inr (i,state p a (f v b))))
    | .load f a => .test 0 (fun _ => loc p a (f v))
    | .branch f a b => .test 0 (fun _ => if f v then loc p a v else loc p b v)
    | .goto f => .test 0 (fun _ => loc p (p (f v)) v)
    | .halt => .test 0 (fun _ => none)

variable (l : L) (v₀ : S)
def program [Fintype K] [Fintype S] (ε : Bool) : Program ε where
  Label := Label p
  finite := inferInstance
  start := loc p (p l) v₀
  code := code p r

def load (r : K → ℕ) (s : Store) (t : K → Word) : Store :=
  fun i => if h : ∃ k, r k = i then t h.choose else s i

theorem load_at {r : K → ℕ} (hr : Function.Injective r) (s : Store) (t : K → Word) (k : K) :
    load r s t (r k) = t k := by
  rw [load,dite_eq_left (show ∃ a, r a = r k from ⟨k,rfl⟩)]
  exact congrArg t (hr (Exists.choose_spec (show ∃ a, r a = r k from ⟨k,rfl⟩)))

theorem load_update [DecidableEq K] {r : K → ℕ} (hr : Function.Injective r) (s : Store) (t : K → Word)
    (k : K) (w : Word) :
    (load r s t).put (r k) w = load r s (Function.update t k w) := by
  funext i
  by_cases h : ∃ j, r j = i
  · obtain ⟨j,rfl⟩ := h
    by_cases a : j = k
    · subst j
      rw [Store.here,load_at hr,Function.update_self]
    rw [Store.away (fun e => a (hr e)),load_at hr,load_at hr,Function.update_of_ne a]
  rw [Store.away (fun e => h ⟨k,e.symm⟩)]
  simp only [load,dite_eq_right h]

def steps : Command K L S → ℕ
  | .push _ _ q | .peek _ _ q | .load _ q => 1 + steps q
  | .pop _ _ q => 1 + (1 + steps q)
  | .branch _ a b => 1 + max (steps a) (steps b)
  | .goto _ | .halt => 1

end Holant.Oracle.TM
