import Framework.MixedEdges

/-! For any fixed ordinary menu, all its serial word-cone points can be supplied together at polynomial cost for each fixed number of colors. No invertibility condition is imposed on the menu. -/
set_option autoImplicit false
set_option maxHeartbeats 1110000
noncomputable section
namespace Holant.Framework.BundledEdges
open Matrix Bond

variable {D B I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable {F : Alphabet D} {r : I → ℕ} (G : Wiring r V E Empty)
variable (H : (i : I) → Diagram F (Fin (r i) × B))

variable {A T : Type} [Fintype A] [Fintype T] [DecidableEq T]
variable (f : A → Cut.Open F B)

def baseCost : ℕ :=
  (Classical.choose (Cut.identity F B)).vertices+Finset.univ.sup (fun i => (f i).vertices)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem sample_graph (u : E → T) (Z : T → Op D B) (p : ∀ t, Z t ∈ Query.generated (Cut.transfer ∘ f)) :
    ∃ (S : Type) (_ : Fintype S) (c : S → ℂ) (Y : S → E → Cut.Open F B),
      Fintype.card S ≤ (budget B D E)^Fintype.card T ∧
      (∀ i e, (Y i e).vertices ≤ size (B := B) (D := D) (E := E) (baseCost f)) ∧
      ∀ w : E × Bool → (B → D), (∏ e, Z (u e) (w (e,false)) (w (e,true)))=
        ∑ i, c i * ∏ e, Cut.transfer (Y i e) (w (e,false)) (w (e,true)) := by
  let I := Classical.choose (Cut.identity F B)
  have a : Cut.transfer I=1 := Classical.choose_spec (Cut.identity F B)
  let N := baseCost f
  have l : ∀ i, (f i).vertices ≤ N := fun i =>
    (Finset.le_sup (f := fun j => (f j).vertices) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  obtain ⟨S,s,c,w,n,k,t⟩ := Query.joint _ Z p u
  refine ⟨S,s,c,fun i e => Query.serial f I (w i (u e)),n,fun i e =>
    (Query.serial_size f I N l (Nat.le_add_right _ _) _).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (k i (u e)) 1)),fun z => ?_⟩
  simp only [Query.serial_transfer f I a]
  exact t (fun e => (z (e,false),z (e,true)))

theorem joint_queries (u : E → T) (Z : T → Op D B)
    (p : ∀ t, Z t ∈ Query.generated (Cut.transfer ∘ f)) :
    Answers G H (value (weight G (labels H)) (Z ∘ u))
      ((budget B D E)^Fintype.card T) (size (B := B) (D := D) (E := E) (baseCost f)) := by
  obtain ⟨S,s,c,Y,h,k,m⟩ := sample_graph f u Z p
  refine ⟨S,s,fun i => fill G H (Y i),c,h,fun i => ?_,?_⟩
  · rw [fill_size]
    exact Nat.add_le_add_left (by simpa using
      (Finset.sum_le_sum (s := Finset.univ) (fun e _ => k i e))) _
  simp only [fill_eval,value,Function.comp_apply,m,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => mul_left_comm ..

end Holant.Framework.BundledEdges
