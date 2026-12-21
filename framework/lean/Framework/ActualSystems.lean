import Framework.OrdinaryDiagrams

/-! The projective ordinary diagrams of any alphabet form a closed system. The binary image is exactly the scalar saturation of the ordinary monoid. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Systems
open Matrix Structure

variable {D A B : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

def actual : System D where
  val A _ := {f | f=0 ∨ ∃ (G : Diagram F A) (c : ℂ), f=c • G.eval}
  property := by
    constructor
    · exact fun _ _ => .inl rfl
    · obtain ⟨G,g⟩ := empty F
      exact .inr ⟨G,1,by rw [one_smul,g]⟩
    · obtain ⟨G,g⟩ := wire F
      exact .inr ⟨G,1,by rw [one_smul,g]⟩
    · rintro A _ f z (rfl|⟨G,c,rfl⟩)
      · exact .inl (smul_zero _)
      exact .inr ⟨G,_,smul_smul ..⟩
    · rintro A B _ _ e f (rfl|⟨G,c,rfl⟩)
      · exact .inl rfl
      exact .inr ⟨Glue.rename G e,c,by funext x;rw [Pi.smul_apply,Pi.smul_apply,Glue.eval_rename]⟩
    · rintro A B _ _ f g (rfl|⟨G,c,rfl⟩) (rfl|⟨H,d,rfl⟩)
      · left;funext x;simp [product]
      · left;funext x;simp [product]
      · left;funext x;simp [product]
      obtain ⟨T,t⟩ := disjoint G H
      right
      refine ⟨T,c*d,?_⟩
      funext x
      simp only [product,Pi.smul_apply,smul_eq_mul,t]
      exact mul_mul_mul_comm ..
    rintro A _ f (rfl|⟨G,c,rfl⟩)
    · left;funext x;simp [contract]
    obtain ⟨T,t⟩ := cap G
    right
    refine ⟨T,c,?_⟩
    funext x
    simp [contract,Pi.smul_apply,t,Finset.mul_sum]

theorem entry (i : Fin F.count) :
    F.entry i ∈ (actual F).val (Fin (F.arity i)) := by
  right
  refine ⟨singleDiagram F i (Equiv.refl _),1,?_⟩
  rw [one_smul]
  exact funext fun x => (singleDiagram_eval F i (Equiv.refl _) x).symm

theorem binary_actual : binaries (actual F)=Paths.binary F := by
  ext M
  rw [Paths.mem_binary]
  change (toTable M=0 ∨ ∃ (G : Diagram F Bool) (c : ℂ), toTable M=c • G.eval) ↔ _
  constructor
  · rintro (p|⟨G,c,e⟩)
    · obtain ⟨G,_⟩ := wire F
      exact ⟨G,0,by rw [zero_smul];ext i j;exact congrFun p (fun b => if b then j else i)⟩
    exact ⟨G,c,by ext i j;exact congrFun e (fun b => if b then j else i)⟩
  rintro ⟨G,c,rfl⟩
  right
  exact ⟨G,c,table_eq (c • G.eval)⟩

end Holant.Framework.Systems
