import Framework.PathProducts

/-! Evaluating arbitrary numbered networks with path labels. The numbering argument follows Holant.BinaryWiring.factored_trace, retaining the actual transfer monoid. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section
namespace Holant.Framework.Paths.Tile
open Matrix Structure
variable {D B : Type} [Fintype D] [DecidableEq D] {S : Family D}

private def splitEdge (n : ℕ) (B : Type) :
    ((Fin (n+1) × Bool) ⊕ B) ≃ (Bool ⊕ ((Fin n × Bool) ⊕ B)) where
  toFun
    | .inl (i,b) => Fin.cases (.inl b) (fun j => .inr (.inl (j,b))) i
    | .inr x => .inr (.inr x)
  invFun
    | .inl b => .inl (0,b)
    | .inr (.inl (j,b)) => .inl (j.succ,b)
    | .inr (.inr x) => .inr x
  left_inv := by
    rintro (⟨i,b⟩ | x)
    · cases i using Fin.cases <;> rfl
    · rfl
  right_inv := by
    rintro (b | ⟨i,b⟩ | x) <;> rfl

theorem close {n : ℕ} {f : (((Fin n × Bool) ⊕ B) → D) → ℂ}
    (h : Tile S Set.univ f) (r : Reversible S) :
    Tile S Set.univ (fun x : B → D => ∑ u : Fin n → D, f (Sum.elim (fun p => u p.1) x)) := by
  induction n with
  | zero =>
    have z := h.change (Equiv.emptySum (Fin 0 × Bool) B)
    convert z using 1
    funext x
    rw [Fintype.sum_unique]
    apply congrArg f
    funext p
    rcases p with ⟨i,_⟩ | b
    · exact Fin.elim0 i
    · rfl
  | succ n ih =>
    have t := ih (contract (h.change (splitEdge n B)) r)
    convert t using 1
    funext x
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun d _ => congrArg f ?_
    funext p
    rcases p with ⟨i,b⟩ | j
    · cases i using Fin.cases <;> simp [Fin.consEquiv,splitEdge]
    · rfl

theorem network {A V : Type} [Fintype V] {a : A → ℕ} {n : ℕ}
    (G : Wiring a V (Fin n) B) (f : (i : A) → (Fin (a i) → D) → ℂ)
    (r : Reversible S) (h : ∀ i, Tile S Set.univ (f i)) : Tile S Set.univ (G.eval f) := by
  have q := all (fun v => f (G.label v)) (fun _ => h _)
  exact (q.change G.pin).close r

theorem binary {f : (Bool → D) → ℂ} (h : Tile S Set.univ f) (r : Reversible S) :
    ∃ M ∈ S, ∃ c : ℂ, ∀ x, f x=c*M (x false) (x true) := by
  obtain ⟨b,E,M,g,d,n,bm,m,_,s,t⟩ := h.peel r (Set.mem_univ false)
  cases b
  · contradiction
  have e : E=∅ := by
    ext a; cases a <;> simp [bm,n]
  rw [e] at s
  obtain ⟨z,k⟩ := s.constant
  exact ⟨M,m,z,fun x => by rw [t,k,mul_comm]⟩

theorem two {M : Matrix D D ℂ} (m : M ∈ S) :
    Tile S Set.univ (fun x : Fin 2 → D => M (x 0) (x 1)) := by
  rw [show (Set.univ : Set (Fin 2))={0,1} by ext x; fin_cases x <;> simp]
  exact pair (by decide) m

theorem wire : Tile S Set.univ (fun x : Fin 2 → D => if x 0=x 1 then (1:ℂ) else 0) := by
  simpa only [one_apply] using two S.one_mem

theorem diagram {F : Alphabet D} (G : Diagram F B) (r : Reversible S)
    (h : ∀ i, Tile S Set.univ (F.entry i)) : Tile S Set.univ G.eval := by
  apply network G.graph F.table r
  rintro (_|i)
  · exact wire
  exact h _

end Holant.Framework.Paths.Tile
