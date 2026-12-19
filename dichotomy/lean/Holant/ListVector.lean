import Holant.ListCases

/-! Enumerating a bounded number of independent finite choices. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Book
open Encoding

def tuples : (n : ℕ) → {A : Fin n → Type} → (∀ i, Book (A i)) → Book (∀ i, A i)
  | 0, _, _ => {
      name := fun _ => []
      inj := fun _ _ _ => funext fun i => Fin.elim0 i
      entries := [fun i => Fin.elim0 i]
      nodup := List.nodup_singleton _
      complete := fun _ => List.mem_singleton.mpr (funext fun i => Fin.elim0 i) }
  | n+1, A, b => ((b 0).prod (tuples n (fun i => b i.succ))).transport (Fin.consEquiv A)

theorem tuple_code (n : ℕ) {A : Fin n → Type} (b : ∀ i, Book (A i)) (t : ∀ i, A i) :
    (tuples n b).name t = vector (fun i => (b i).name (t i)) := by
  induction n with
  | zero => simp [tuples,vector,pack]
  | succ n ih =>
    change push ((b 0).name (t 0)) ((tuples n (fun i => b i.succ)).name (fun i => t i.succ)) = _
    rw [ih]
    simp [vector,List.ofFn_succ,pack]

def functions {A : Type} {P : A → Type} (a : Book A) (b : ∀ i, Book (P i)) :
    Book (∀ i, P i) :=
  (tuples a.entries.length (fun i => b (a.order.symm i))).transport
    (Equiv.piCongrLeft P a.order.symm)

theorem function_code {A : Type} {P : A → Type} (a : Book A) (b : ∀ i, Book (P i)) (t : ∀ i, P i) :
    (functions a b).name t = vector (fun i =>
      (b (a.order.symm i)).name (t (a.order.symm i))) := tuple_code _ _ _

variable {X : Type} {enc : X → Word}

theorem constant_tuples (k : ℕ) {n : X → ℕ} (e : n = fun _ => k)
    {A : ∀ x, Fin (n x) → Type} (b : ∀ x i, Book (A x i))
    (hb : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Listable code (fun y => b (r y) (i y))) :
    Listable enc (fun x => tuples (n x) (b x)) := by
  subst n
  induction k with
  | zero =>
    exact Builds.const _ (Tape.array (fun _ : Unit => []) [()])
  | succ k ih =>
    simp only [tuples]
    apply list_transport
    apply list_prod (hb id (fun _ => 0) (.identity _) (.const _ 0))
    apply ih (fun x i => b x i.succ)
    intro Y c r i hr hi
    exact hb r (fun y => (i y).succ) hr (hi.add (.const _ 1))

theorem list_tuples {n : X → ℕ} {N : ℕ} (h : Counts enc n) (hn : ∀ x, n x ≤ N)
    {A : ∀ x, Fin (n x) → Type} (b : ∀ x i, Book (A x i))
    (hb : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Listable code (fun y => b (r y) (i y))) :
    Listable enc (fun x => tuples (n x) (b x)) := by
  let f := fun x => (⟨n x,Nat.lt_succ_of_le (hn x)⟩ : Fin (N+1))
  have k : Tests enc f := Known.finite fun i =>
    (h.eq (.const _ i.val)).iff (fun _ => by rw [Fin.ext_iff])
  apply k.casesOn
  intro i
  exact constant_tuples (n := fun y : {x // f x = i} => n y.val) i.val
    (funext fun y => congrArg Fin.val y.property) (fun y => b y.val)
    (fun r j => hb (Subtype.val ∘ r) j)

end Holant.Oracle.Book
