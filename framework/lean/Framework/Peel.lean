import Framework.Tiles

/-! Extracting the unique path factor incident to a specified pin. Reversal transposes its transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Paths.Tile
open Matrix

variable {D B : Type} [Fintype D] [DecidableEq D]
variable {S : Family D} {C : Set B} {f : (B → D) → ℂ}

theorem pair {i j : B} {M : Matrix D D ℂ} (d : i ≠ j) (m : M ∈ S) :
    Tile S {i,j} (fun x => M (x i) (x j)) := by
  rw [show ({i,j} : Set B)=insert i (insert j ∅) by ext; simp]
  simpa only [mul_one] using
    link d (Set.notMem_empty i) (Set.notMem_empty j) m (const 1)

theorem peel (h : Tile S C f) (r : Reversible S) {a : B} (p : a ∈ C) :
    ∃ (b : B) (E : Set B) (M : Matrix D D ℂ) (g : (B → D) → ℂ),
    a≠b ∧ a ∉ E ∧ b ∉ E ∧ M ∈ S ∧ C=insert a (insert b E) ∧
    Tile S E g ∧ ∀ x, f x=M (x a) (x b)*g x := by
  induction h with
  | const t => exact (Set.notMem_empty _ p).elim
  | @link C f i j M d u v m t ih =>
    rcases p with e|e|p
    · subst a
      exact ⟨_,_,_,_,d,u,v,m,rfl,t,fun _ => rfl⟩
    · subst a
      exact ⟨_,_,_,_,d.symm,v,u,r M m,Set.insert_comm ..,t,fun _ => rfl⟩
    obtain ⟨b,E,N,g,w,q,s,n,rfl,hs,z⟩ := ih p
    simp only [Set.mem_insert_iff, not_or] at u v
    refine ⟨b,_,N,_,w,?_,?_,n,?_,link d u.2.2 v.2.2 m hs,?_⟩
    · simp [Ne.symm u.1,Ne.symm v.1,q]
    · simp [Ne.symm u.2.1,Ne.symm v.2.1,s]
    · ext; simp only [Set.mem_insert_iff];tauto
    intro x
    simp only [z]
    exact mul_left_comm _ _ _

theorem constant (h : Tile S ∅ f) : ∃ t, ∀ x, f x=t := by
  have k {C : Set B} {g : (B → D) → ℂ} (t : Tile S C g) (n : C=∅) :
      ∃ v, ∀ x, g x=v := by
    cases t with
    | const a => exact ⟨a,fun _ => rfl⟩
    | @link C g i j M _ _ _ _ _ => exact (Set.notMem_empty i (n ▸ Set.mem_insert i (insert j C))).elim
  exact k h rfl

end Holant.Framework.Paths.Tile
