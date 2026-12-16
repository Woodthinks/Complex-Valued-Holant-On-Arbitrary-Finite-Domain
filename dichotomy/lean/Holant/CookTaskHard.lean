import Holant.CookTask

/-! Hardness for the exact-size independent-set problem in an explicit
adjacency-list-of-rows representation. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook
open Oracle Encoding

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {t : X → Task}

def square {n : ℕ} (a : Fin n → Fin n → Word) : Word := vector (fun i => vector (a i))

theorem square_injective {n : ℕ} : Function.Injective (square (n := n)) := by
  intro a b h
  exact funext (fun i => vector_injective (congrFun (vector_injective h) i))

theorem Explicit.square (h : Explicit ε ok enc t)
    (f : (x : X) → Fin (t x).n → Fin (t x).n → Word)
    (program : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (i j : (y : Y) → Fin (t (a y)).n),
      Builds ε ok code (fun y => enc (a y)) → Unary ε ok code (fun y => (i y).val) →
      Unary ε ok code (fun y => (j y).val) →
      Builds ε ok code (fun y => f (a y) (i y) (j y))) :
    Builds ε ok enc (fun x => Cook.square (f x)) := by
  let n := fun x => (t x).n
  let m := fun y : Range n => n y.1
  have hi := Unary.index (ε := ε) (ok := ok) enc n
  have hj := Unary.index (ε := ε) (ok := ok) (atIndex enc n) m
  have p := program (fun y : Range m => y.1.1) (fun y => y.1.2) (fun y => y.2)
    ((Builds.base enc n).atBase m) (hi.atBase m) hj
  exact Builds.collect_vector (fun x i => vector (f x i)) h.vertices
    (Builds.collect_vector (fun y j => f y.1 y.2 j) (h.vertices.atBase n) p)

namespace Task
open scoped Classical

def encode (u : Task) := push (unary u.n) (push (unary u.m)
  (square (fun i j => [decide (u.bad i j)])))

def target (u : Task) := u.eval.bits

theorem injective : Function.Injective encode := by
  rintro ⟨n,m,hn,hm,b⟩ ⟨n',m',hn',hm',b'⟩ h
  obtain ⟨h₁,h₂⟩ := push_eq.mp h
  obtain ⟨h₂,h₃⟩ := push_eq.mp h₂
  have en : n = n' := unary_eq.mp h₁
  have em : m = m' := unary_eq.mp h₂
  subst n' m'
  have e : b = b' := by
    funext i j
    have e := congrFun (congrFun (square_injective h₃) i) j
    simpa using e
  subst b'
  rfl

theorem encode_program (h : Explicit ε ok enc t) :
    Builds ε ok enc (fun x => encode (t x)) := by
  have b := h.square (fun x i j => [decide ((t x).bad i j)]) (by
    intro Y code a i j ha hi hj
    exact (h.forbidden a i j ha hi hj).output (fun p => [decide p]))
  exact (Builds.field h.vertices (Builds.field h.request b))

theorem hard_of_program {S : Type} {e answer : S → Word}
    (legal : ∃ A, Matches e answer A)
    (solve : ∀ v : Verifier, Builds true (Matches e answer) id
      (fun x => target (Tableau.task v x))) : Hard e answer := by
  refine ⟨legal,?_⟩
  rintro f ⟨v,hf⟩
  apply Builds.reduces
  apply (solve v).congr
  intro x
  rw [target,Tableau.task_count,hf]

theorem hard : Hard encode target := by
  apply hard_of_program (has_completion_iff.mpr (fun _ _ h => congrArg _ (injective h)))
  intro v
  apply Builds.query (Tableau.task v) (encode_program (Tableau.explicit v))
  have size : PolyCost (fun x : Word => x.length) (fun x => v.length.eval x.length) :=
    ⟨v.length,fun _ => le_rfl⟩
  refine (size.add (PolyCost.const _ 1)).smaller ?_
  intro x
  rw [target,Tableau.task_count]
  exact count_length v x

end Task
end Holant.Cook
