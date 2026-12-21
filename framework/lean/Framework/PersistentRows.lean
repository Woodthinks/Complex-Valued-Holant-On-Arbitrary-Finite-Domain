import Framework.ConeRows

/-! Persistence of all binary and bundled rows under any adjunction inside the levelwise completion. The full cone is characterized using positive powers alone. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace Holant.Framework.Systems
open Interpolation Matrix Structure

variable {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
variable (F : Alphabet D)

theorem single (M : Matrix D D ℂ) :
    toTable M ∈ (completion (actual F)).val Bool ↔ tab M ∈ Rows.whole (ordinaryMonoid F) := by
  let b : Table D Bool → (D × D → ℂ) := fun g p => g (fun a => if a then p.2 else p.1)
  let T := scaling (tab '' ordinary F)
  change toTable M ∈ hull ((actual F).val Bool) ↔ tab M ∈ hull T
  constructor
  · intro h
    change b (toTable M) ∈ hull T
    refine hull_substitution (f := b) (T := T) (fun _ => Regular.var _) ?_ h
    rintro _ (rfl|⟨G,c,rfl⟩)
    · exact subset_hull _ ⟨0,_,⟨1,one_mem_ordinary F,rfl⟩,zero_smul ..⟩
    exact subset_hull _ ⟨c,_,⟨_,⟨G,rfl⟩,rfl⟩,rfl⟩
  intro h
  refine hull_substitution (f := fun y => toTable (mat y)) (v := tab M)
    (fun x => Regular.var (x false,x true)) ?_ h
  rintro _ ⟨c,_,⟨_,⟨G,rfl⟩,rfl⟩,rfl⟩
  exact subset_hull _ (.inr ⟨G,c,table_eq (c • G.eval)⟩)

theorem powers (M : Matrix (ι → D) (ι → D) ℂ) :
    unbend M ∈ (completion (actual F)).val (ι × Bool) ↔
      ∀ n : ℕ, 0<n → power n (tab M) ∈ layer (tab '' Cut.ordinary F ι) n := by
  rw [bent,cone_iff]
  refine ⟨fun t n _ => t n,fun t n => ?_⟩
  cases n with
  | zero =>
    apply Submodule.subset_span
    refine ⟨_,⟨1,Cut.identity F ι,rfl⟩,?_⟩
    funext x
    simp [power]
  | succ n => exact t _ (Nat.succ_pos n)

variable {F} {G : Alphabet D} (h : completion (actual F)=completion (actual G))
include h

theorem cuts (ι : Type) [Fintype ι] [DecidableEq ι] :
    Rows.whole (Cut.transfers F ι)=Rows.whole (Cut.transfers G ι) := by
  ext x
  change tab (mat x) ∈ cone (tab '' Cut.ordinary F ι) ↔ tab (mat x) ∈ cone (tab '' Cut.ordinary G ι)
  rw [← bent,h,bent]

theorem groups (ι : Type) [Fintype ι] [DecidableEq ι] :
    Rows.boundary (Cut.transfers F ι)=Rows.boundary (Cut.transfers G ι) :=
  Set.Subset.antisymm (Rows.dominates (cuts h ι).subset) (Rows.dominates (cuts h ι).symm.subset)

variable [Nonempty D]

theorem all_rows (ι : Type) [Fintype ι] [DecidableEq ι] :
    Rows.row (Cut.transfers F ι)=Rows.row (Cut.transfers G ι) := Rows.same_row (cuts h ι)

theorem first_row (r : Row) : InRow F r ↔ InRow G r := by
  have k : Rows.whole (ordinaryMonoid F)=Rows.whole (ordinaryMonoid G) := by
    ext x
    exact (single F (mat x)).symm.trans (by rw [h]; exact single G (mat x))
  rw [Rows.one_wire,Rows.one_wire,Rows.same_row k]

end Holant.Framework.Systems
