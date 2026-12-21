import Framework.BundleQuery

/-! An availability certificate uses one finite list of ordinary query diagrams for every context with a fixed number of occurrences. A point of the ordinary unit cone has such certificates with explicit bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.BundledEdges
open Matrix

variable {D B : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] {F : Alphabet D}

structure Supply (F : Alphabet D) (Q : Op D B) (n k w : ℕ) : Prop where
  query : ∃ (I : Type) (_ : Fintype I) (f : I → Cut.Open F B) (c : I → ℂ),
    Fintype.card I ≤ k ∧ (∀ i, (f i).vertices ≤ w) ∧
    ∀ C : Query.Context F B n Empty, Query.result C Q Empty.elim=
      ∑ i, c i * (Query.fill n (f i) C).eval Empty.elim

theorem ordinary {Q : Op D B} (q : Q ∈ Cut.ordinary F B) :
    ∃ w, ∀ n, Supply F Q n 1 w := by
  obtain ⟨G,rfl⟩ := q
  refine ⟨G.vertices,fun n => ⟨⟨Unit,inferInstance,fun _ => G,fun _ => 1,by simp,
    fun _ => le_rfl,fun C => ?_⟩⟩⟩
  rw [Fintype.sum_unique,one_mul,Query.diagram]

theorem menu (F : Alphabet D) (B : Type) [Fintype B] [DecidableEq B] :
    ∃ N, ∀ Q ∈ Rows.boundary (Cut.transfers F B), ∀ n, Supply F Q n
      (Query.bound (B → D) n) ((Query.bound (B → D) n+1)*N) := by
  obtain ⟨J,w,f,A,N,_,_,t⟩ := Query.bounded F B
  let m := A.vertices+Finset.univ.sup (fun i => (f i).vertices)
  have b : ∀ i, (f i).vertices ≤ m := fun i =>
    (Finset.le_sup (f := fun j => (f j).vertices) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  refine ⟨m,fun Q h n => ?_⟩
  obtain ⟨s,k,l,_,_,r⟩ := t n
  obtain ⟨c,e⟩ := r Q h
  refine ⟨⟨s,inferInstance,fun i => Query.serial f A i.val,c,by simpa using k,fun i => ?_,
    fun C => e C Empty.elim⟩⟩
  exact (Query.serial_size f A m b (Nat.le_add_right _ _) i.val).trans
    (Nat.mul_le_mul_right m (Nat.add_le_add_right (l _ i.property) 1))

end Holant.Framework.BundledEdges
