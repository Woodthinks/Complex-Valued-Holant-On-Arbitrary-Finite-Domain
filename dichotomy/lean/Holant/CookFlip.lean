import Holant.CookSigned
import Holant.CookInverse

/-!
# Simultaneous reversal of selected ports

A negative port uses the inverse permutation of its own colour and
sign. This construction leaves all labels and the vertex order intact.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle
open scoped Classical

variable {C D X L : Type} {A : Bundle C} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {R : Presentation ℂ}

theorem Available.orient {b : ∀ c, A.port c → Bool} {G : X → Net (signedBundle A b) L}
    (h : Available ε ok enc G) (k : C × Bool) (p : (signedBundle A b).port k) :
    Unary ε ok (atIndex enc (fun x => (G x).n))
      (fun y => (Net.orient A b (G y.1) k (y.2,p)).1.val) ∧
    Known ε ok (atIndex enc (fun x => (G x).n))
      (fun y => (Net.orient A b (G y.1) k (y.2,p)).2) := by
  rcases k with ⟨c,_|_⟩
  · exact ⟨h.next (c,false) p,h.side (c,false) p⟩
  · exact h.inverse (c,true) p

theorem Available.unsigned {b : ∀ c, A.port c → Bool} {G : X → Net (signedBundle A b) L}
    (h : Available ε ok enc G) :
    Available ε ok enc (fun x => Net.unsigned A b (G x)) := by
  refine ⟨h.order,h.tag,?_,?_⟩
  · intro c p
    exact (h.orient (c,b c p) ⟨p,rfl⟩).1
  · intro c p
    exact (h.orient (c,b c p) ⟨p,rfl⟩).2.map (fun i => i.val)

variable [Fintype C] [DecidableEq C] [Fintype D] {S : Set (Gate A D)}

theorem Solver.reversePorts {T : L → Gate A D} (s : Solver ε ok R T)
    (b : ∀ c, A.port c → Bool) :
    Solver ε ok R (fun i => signedGate A b (T i)) := by
  intro Y code H p
  exact (s _ p.unsigned).cong (fun y => (Net.signed_value A b (H y) T).symm)

theorem Pool.reversePorts (s : Pool ε ok R S) (b : ∀ c, A.port c → Bool) :
    Pool ε ok R (signedGate A b '' S) := by
  intro L _ T h
  choose t m e using h
  have p : Solver ε ok R t := s t m
  rw [← (funext e : (fun i => signedGate A b (t i)) = T)]
  intro Y code G hG
  exact p.reversePorts b G hG

theorem Supply.reversePorts (s : Supply ε ok S) (b : ∀ c, A.port c → Bool) :
    Supply ε ok (signedGate A b '' S) := by
  obtain ⟨K,fin,alg,p⟩ := s
  exact ⟨K,fin,alg,fun R h => (p R h).reversePorts b⟩

theorem FiniteSupply.reversePorts (s : FiniteSupply ε ok S) (b : ∀ c, A.port c → Bool) :
    FiniteSupply ε ok (signedGate A b '' S) := by
  intro U fin sub
  let : Fintype U := fin.fintype
  choose t m e using fun i : U => sub i.property
  have r : Set.range t ⊆ S := by rintro _ ⟨i,rfl⟩; exact m i
  apply ((s _ (Set.finite_range t) r).reversePorts b).restrict
  intro M h
  exact ⟨t ⟨M,h⟩,⟨⟨M,h⟩,rfl⟩,e _⟩

end Holant.Cook.Directed
