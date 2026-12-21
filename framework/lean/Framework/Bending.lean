import Framework.ClosedSystems
import Framework.OrdinaryWords

/-! Bending identifies the completed tables on a doubled boundary with the scalar cone of all ordinary transfers. The zero tensor is covered by the ordinary identity wire. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
noncomputable section
namespace Holant.Framework.Systems
open Matrix Interpolation

variable {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
variable (F : Alphabet D)

def unbend (M : Matrix (ι → D) (ι → D) ℂ) : Table D (ι × Bool) :=
  fun z => M (fun i => z (i,false)) (fun i => z (i,true))

def bend (f : Table D (ι × Bool)) : (ι → D) × (ι → D) → ℂ :=
  fun p => f (fun i : ι × Bool => if i.2 then p.2 i.1 else p.1 i.1)

omit [Fintype ι] [DecidableEq ι] in
theorem unbend_transfer (G : Cut.Open F ι) : unbend (Cut.transfer G)=G.eval := by
  funext x
  apply congrArg G.eval
  funext i
  rcases i with ⟨i,_|_⟩ <;> rfl

omit [DecidableEq ι] in
theorem bent {M : Matrix (ι → D) (ι → D) ℂ} :
    unbend M ∈ (completion (actual F)).val (ι × Bool) ↔
    tab M ∈ cone (tab '' Cut.ordinary F ι) := by
  constructor
  · intro h
    change bend (unbend M) ∈ hull (scaling (tab '' Cut.ordinary F ι))
    change unbend M ∈ hull ((actual F).val (ι × Bool)) at h
    refine hull_substitution (f := bend (D := D) (ι := ι)) (S := (actual F).val (ι × Bool))
      (v := unbend M) (T := scaling (tab '' Cut.ordinary F ι))
      (fun p => Regular.var (fun i : ι × Bool => if i.2 then p.2 i.1 else p.1 i.1)) ?_ h
    rintro _ (rfl|⟨G,c,rfl⟩)
    · apply subset_hull
      exact ⟨0,_,⟨1,Cut.identity F ι,rfl⟩,zero_smul ..⟩
    exact subset_hull _ ⟨c,_,⟨_,⟨G,rfl⟩,rfl⟩,rfl⟩
  intro h
  change unbend M ∈ hull ((actual F).val (ι × Bool))
  refine hull_substitution (f := fun x => unbend (mat x)) (S := scaling (tab '' Cut.ordinary F ι))
    (v := tab M) (T := (actual F).val (ι × Bool))
    (fun x => Regular.var (fun i : ι => x (i,false),fun i : ι => x (i,true))) ?_ h
  rintro _ ⟨c,_,⟨_,⟨G,rfl⟩,rfl⟩,rfl⟩
  apply subset_hull
  exact .inr ⟨G,c,by rw [← unbend_transfer F G];rfl⟩

theorem cone_input {M : Matrix (ι → D) (ι → D) ℂ}
    (h : M ∈ Rows.boundary (Cut.transfers F ι)) :
    unbend M ∈ (completion (actual F)).val (ι × Bool) := by
  apply (bent F).mpr
  apply cone_mono _ h
  rintro _ ⟨A,m,rfl⟩
  exact subset_cone _ ⟨A,m.1,rfl⟩

end Holant.Framework.Systems
