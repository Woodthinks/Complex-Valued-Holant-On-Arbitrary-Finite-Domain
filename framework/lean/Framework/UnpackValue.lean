import Framework.LetterWiring

/-! The value of a compatible assignment is the value of the expanded instance. The test for lengths uses only incidences and the length map, with an explicit linear bound on expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open Plans

variable {D I V E : Type} {m : ℕ} {F : Alphabet D} (A : I → Box F m)
variable {l : V → I} (p : Layout (sizes A) l E) [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D]

theorem incompatible (k : ¬∃ w, Compatible A p w) :
    (wiring p).eval (fun i => (A i).entry) Empty.elim=0 := by
  apply Finset.sum_eq_zero
  intro z _
  by_contra u
  exact k ⟨_,forced A p u⟩

variable {w : E → Fin m} (h : Compatible A p w)

theorem evaluation :
    (wiring p).eval (fun i => (A i).entry) Empty.elim=
      (wiring (expand A p h)).eval F.table Empty.elim := by
  symm
  apply Fintype.sum_of_injective _ (separate w)
  · intro z k
    exact Classical.byContradiction fun u => k (through A p h u)
  exact fun x => (summand A p h x).symm

omit [Fintype D] [DecidableEq D] [DecidableEq E] in
theorem bound {b : ℕ} (k : ∀ i, (A i).vertices ≤ b) :
    (Diagram.ofWiring (F := F) (wiring (expand A p h))).size ≤
      b*Fintype.card V+m*Fintype.card E := by
  change Fintype.card (Vertices A l)+Fintype.card (Letters w) ≤ _
  simp only [Vertices,Letters,Place,Fintype.card_sigma,Fintype.card_fin]
  apply Nat.add_le_add
  · apply (Finset.sum_le_sum (s := Finset.univ) (fun v _ => k (l v))).trans
    simp [mul_comm]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (w i).isLt)).trans
  simp [mul_comm]

theorem reduce {b : ℕ} (k : ∀ i, (A i).vertices ≤ b) :
    (wiring p).eval (fun i => (A i).entry) Empty.elim=0 ∨
      ∃ G : Instance F, G.size ≤ b*Fintype.card V+m*Fintype.card E ∧
        (wiring p).eval (fun i => (A i).entry) Empty.elim=Holant.partition G := by
  by_cases u : ∃ w, Compatible A p w
  · obtain ⟨w,t⟩ := u
    refine Or.inr ⟨_,bound A p t k,?_⟩
    rw [evaluation A p t,Holant.partition,Diagram.eval_ofWiring]
  exact Or.inl (incompatible A p u)

end Holant.Framework.Packing
