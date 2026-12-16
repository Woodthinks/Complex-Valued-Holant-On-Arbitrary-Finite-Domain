import Holant.Network
import Mathlib.Tactic.Ring

/-! Substitution on a finite cover. The generic statement permits any number
of loops. Each loop is assigned an independent permutation of the sheets. -/

set_option autoImplicit false
namespace Holant
namespace Wiring

variable {I V E A S D R : Type} {r : I → ℕ}
variable (G : Wiring r V E (A × Bool)) (σ : A → Equiv.Perm S)

def route (a : A) (b : Bool) : Equiv.Perm S :=
  if b then σ a else Equiv.refl S

def boundary (x : S → A → D) (s : S) (p : A × Bool) : D :=
  x (route σ p.1 p.2 s) p.1

def regroup (P : V → Type) : (Σ sv : S × V, P sv.2) ≃ S × (Σ v, P v) where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun p := ⟨(p.1, p.2.1), p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def routeEquiv : S × ((E × Bool) ⊕ (A × Bool)) ≃ (S × (E ⊕ A)) × Bool where
  toFun
    | (s, .inl (e, i)) => ((s, .inl e), i)
    | (s, .inr (a, i)) => ((route σ a i s, .inr a), i)
  invFun
    | ((s, .inl e), i) => (s, .inl (e, i))
    | ((s, .inr a), i) => ((route σ a i).symm s, .inr (a, i))
  left_inv := by rintro ⟨s, ⟨e, i⟩ | ⟨a, i⟩⟩ <;> simp
  right_inv := by rintro ⟨⟨s, e | a⟩, i⟩ <;> simp

def expand : Wiring r (S × V) (S × (E ⊕ A)) Empty where
  label t := G.label t.2
  pin := (regroup (fun v => Fin (r (G.label v)))).trans
    (((Equiv.refl S).prodCongr G.pin).trans
      ((routeEquiv σ).trans (Equiv.sumEmpty _ Empty).symm))

def assignment : ((S → A → D) × (S → E → D)) ≃ (S × (E ⊕ A) → D) where
  toFun p t := Sum.elim (p.2 t.1) (p.1 t.1) t.2
  invFun f := (fun s a => f (s,.inr a), fun s e => f (s,.inl e))
  left_inv _ := rfl
  right_inv := by intro f; funext t; rcases t with ⟨s, e | a⟩ <;> rfl

theorem port_expand (x : S → A → D) (u : S → E → D) (s : S) (v : V)
    (j : Fin (r (G.label v))) :
    (G.expand σ).port (assignment (x,u)) Empty.elim (s,v) j =
      G.port (u s) (boundary σ x s) v j := by
  change assignment (x,u) (routeEquiv σ (s, G.pin ⟨v,j⟩)).1 =
    Sum.elim (fun p : E × Bool => u s p.1) (boundary σ x s) (G.pin ⟨v,j⟩)
  rcases G.pin ⟨v,j⟩ with ⟨e, i⟩ | ⟨a, i⟩ <;> rfl

variable [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable [Fintype D] [CommSemiring R]

def coverSum (T : (A × Bool → D) → R) : R :=
  ∑ x : S → A → D, ∏ s, T (boundary σ x s)

variable [Fintype V] [Fintype E] [DecidableEq E]

theorem eval_expand (f : (i : I) → (Fin (r i) → D) → R) :
    (G.expand σ).eval f Empty.elim = coverSum σ (G.eval f) := by
  unfold eval coverSum
  rw [← (assignment (S := S) (D := D) (A := A) (E := E)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl ?_
  intro u _
  unfold term
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl ?_
  intro s _
  refine Finset.prod_congr rfl ?_
  intro v _
  change f (G.label v) _ = f (G.label v) _
  exact congrArg _ (funext (G.port_expand σ x u s v))

end Wiring

structure Cover where
  n : ℕ
  π : Equiv.Perm (Fin n)
  η : Equiv.Perm (Fin n)

namespace Cover
variable {D R : Type}

def perm (c : Cover) (b : Bool) : Equiv.Perm (Fin c.n) := if b then c.η else c.π

def args (a b c d : D) : Port → D
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

def pairAssignments (S : Type) : ((S → D) × (S → D)) ≃ (S → Bool → D) where
  toFun f i b := if b then f.2 i else f.1 i
  invFun g := (fun i => g i false, fun i => g i true)
  left_inv _ := rfl
  right_inv := by intro g; funext i b; cases b <;> rfl

variable [Fintype D] [CommSemiring R]

def value (c : Cover) (T : (Port → D) → R) : R :=
  ∑ a : Fin c.n → D, ∑ b : Fin c.n → D,
    ∏ j, T (args (a j) (a (c.π j)) (b j) (b (c.η j)))

theorem value_eq_sum (c : Cover) (T : (Port → D) → R) :
    c.value T = Wiring.coverSum c.perm T := by
  unfold value Wiring.coverSum
  rw [← (pairAssignments (D := D) (Fin c.n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  refine Finset.prod_congr rfl ?_
  intro j _
  apply congrArg T
  funext p
  rcases p with ⟨_|_, _|_⟩ <;> rfl

end Cover

namespace Diagram
variable {D : Type} {F : Alphabet D} (G : Gadget F) (c : Cover)

/-- The local orientation label has a fixed, computable number. -/
def loopNo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv := by decide
  right_inv := by decide

def edgeNo (m n : ℕ) : (Fin m × (Fin n ⊕ Bool)) ≃ Fin (m * (n+2)) :=
  ((Equiv.refl _).prodCongr
    ((Equiv.sumCongr (Equiv.refl _) loopNo).trans finSumFinEquiv)).trans finProdFinEquiv

theorem edgeNo_inl {m n : ℕ} (s : Fin m) (e : Fin n) :
    (edgeNo m n (s,.inl e)).val = e.val + (n+2) * s.val := rfl

theorem edgeNo_inr {m n : ℕ} (s : Fin m) (a : Bool) :
    (edgeNo m n (s,.inr a)).val = n + a.toNat + (n+2) * s.val := by
  cases a <;> rfl

/-- Explicit sheet-major numbering. Using an arbitrary equivalence of a
finite type with Fin here would leave the bit-level query unspecified. -/
def expand : Instance F where
  vertices := c.n * G.vertices
  edges := c.n * (G.edges + 2)
  graph := (G.graph.expand c.perm).rename finProdFinEquiv.symm (edgeNo c.n G.edges)

theorem size_expand : (G.expand c).size = c.n * (G.size + 2) := by
  simp only [size,expand]
  ring

theorem partition_expand [Fintype D] [DecidableEq D] :
    partition (G.expand c) = c.value G.eval := by
  rw [partition, Diagram.eval, expand, Wiring.eval_rename, Wiring.eval_expand, Cover.value_eq_sum]
  rfl

theorem numbering_invariant [Fintype D] [DecidableEq D] :
    partition (G.expand c) = partition (ofWiring (G.graph.expand c.perm)) := by
  rw [partition_expand,partition,eval_ofWiring,Wiring.eval_expand, Cover.value_eq_sum]
  rfl

end Diagram
end Holant
