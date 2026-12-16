import Holant.MachineScan

/-! Indexing the juxtaposition of two dynamically sized tables. -/

set_option autoImplicit false
namespace Holant.Oracle

variable {X : Type} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {m n : X → ℕ}

theorem Builds.juxtapose (hm : Unary ε ok enc m)
    (f : (x : X) → Fin (m x + n x) → Word)
    (a : Builds ε ok (atIndex enc m) (fun y => f y.1 (finSumFinEquiv (.inl y.2))))
    (b : Builds ε ok (atIndex enc n) (fun y => f y.1 (finSumFinEquiv (.inr y.2)))) :
    Builds ε ok (atIndex enc (fun x => m x + n x)) (fun y => f y.1 y.2) := by
  let k := fun x => m x + n x
  have j := Unary.index (ε := ε) (ok := ok) enc k
  have u := hm.atBase k
  have r := Builds.base (ε := ε) (ok := ok) enc k
  apply (j.lt u).casesOn
  intro t
  let T := {y : Range k // (y.2.val < m y.1) = t}
  let read := r.pullback (fun z : T => z.val)
  by_cases h : t
  · let p := fun z : T => (⟨z.val.1,⟨z.val.2.val,Eq.mpr z.property h⟩⟩ : Range m)
    apply (a.read p (read.field (Builds.pullback j (fun z : T => z.val)))).congr
    intro z
    exact congrArg (f z.val.1) (Fin.ext rfl)
  · have lo (z : T) : m z.val.1 ≤ z.val.2.val := Nat.le_of_not_gt (fun e => h (Eq.mp z.property e))
    let p := fun z : T => (⟨z.val.1,⟨z.val.2.val - m z.val.1,by
      have v := z.val.2.isLt
      unfold k at v
      have w := lo z
      omega⟩⟩ : Range n)
    apply (b.read p (read.field (Builds.pullback (j.sub u) (fun z : T => z.val)))).congr
    intro z
    exact congrArg (f z.val.1) (Fin.ext (Nat.add_sub_of_le (lo z)))

theorem Known.juxtapose (hm : Unary ε ok enc m)
    (f : (x : X) → Fin (m x + n x) → Bool)
    (a : Known ε ok (atIndex enc m) (fun y => f y.1 (finSumFinEquiv (.inl y.2))))
    (b : Known ε ok (atIndex enc n) (fun y => f y.1 (finSumFinEquiv (.inr y.2)))) :
    Known ε ok (atIndex enc (fun x => m x + n x)) (fun y => f y.1 y.2) := by
  exact (Builds.juxtapose hm (n := n) (fun x i => [f x i])
    (a.output (fun p => [p])) (b.output (fun p => [p]))).head.map (fun w => w.getD false)

end Holant.Oracle
