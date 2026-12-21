import Framework.SameTable
import Framework.HardCell
import Framework.OneMask
import Framework.CopyPass

/-! All sixteen cells on four states. The examples in each row use the same projective binary table. The complexity conclusions consume exactly the companion criterion. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure

def menu : Column → Kind
  | .P => .plain
  | .T => .triple
  | .Q => .copy
  | .H => .six

def level : Column → Option ℕ
  | .P => none
  | .H => some 6
  | .T | .Q => some 4

theorem card : Fintype.card D=4 := by rw [Fintype.card_prod,ZMod.card]

theorem sixteen (r : Row) (s : Column) :
    ClassifiedAt (lang r (menu s)) (r,s) (level s) ∧ Directed.Passes (lang r (menu s)) := by
  have p : ClassifiedAt (lang r (menu s)) (r,s) (level s) := by
    refine ⟨⟨rows _ _,?_⟩,?_⟩
    · cases s
      · exact plain r
      · exact ⟨6,by decide,six_H r⟩
      · exact copy_Q r
      · exact triple_T r
    cases s
    · exact plain r
    · exact six_H r
    · exact (four_iff _).mpr (witness_four_of_Q _ (copy_Q r))
    · exact (four_iff _).mpr (triple_witness r)
  refine ⟨p,?_⟩
  by_cases n : s=.Q
  · subst s;exact copy_pass r
  exact pass_of_cell _ p n

theorem mixed (r : Row) :
    ClassifiedAt (lang r .hard) (r,.Q) (some 4) ∧ ¬Directed.Passes (lang r .hard) ∧
      binaryTable (lang r .copy)=binaryTable (lang r .hard) :=
  ⟨⟨⟨rows _ _,hard_Q r⟩,(four_iff _).mpr (witness_four_of_Q _ (hard_Q r))⟩,
    failure r,same_table _ _ _⟩

theorem all_cells (d : ∀ c r, DichotomyFor (lang r c)) (r : Row) :
    (∀ s, ClassifiedAt (lang r (menu s)) (r,s) (level s) ∧ Easy (lang r (menu s))) ∧
    (ClassifiedAt (lang r .hard) (r,.Q) (some 4) ∧ Difficult (lang r .hard)) ∧
    (∀ s, binaryTable (lang r (menu s))=binaryTable (lang r .hard)) :=
  ⟨fun s => ⟨(sixteen r s).1,(d _ _).1 (sixteen r s).2⟩,
   ⟨(mixed r).1,((d _ _).2 (failure r)).1⟩,fun _ => same_table _ _ _⟩

end Holant.Framework.Examples
