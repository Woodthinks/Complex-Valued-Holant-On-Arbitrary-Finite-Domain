import Holant.ChannelFlagSites

/-!
# A fine tuple of physical coordinates

Specifying one block and one label per internal position gives
a Cartesian product of carrier coordinates inside the word space.
Blockwise product frames preserve each of these Cartesian products.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Physical

open Matrix Finset Fiber Controlled
open scoped Classical

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] {E : R → Format D}

structure Fine (E : R → Format D) where
  block : ∀ i, (E i).Block
  label : ∀ i, (E i).Pos (block i) → D

namespace Fine

variable (A : Fine E)

abbrev Position := Σ i, (E i).Pos (A.block i)

def site (j : A.Position) : Site E := ⟨j.1,A.block j.1,j.2,A.label j.1 j.2⟩

abbrev Vec (j : A.Position) := Carrier E (A.site j)
abbrev Word := ∀ j, A.Vec j

def row : A.Word ↪ (R → D) where
  toFun x i := (E i).slot (A.block i) (fun j => (x ⟨i,j⟩).val)
  inj' x y h := by
    funext j
    exact Subtype.ext (congrFun (((E j.1).slot (A.block j.1)).injective (congrFun h j.1)) j.2)

def acts (s : R → Bool) (rev : Bool) (B : SiteFrame E K) :=
  fun i => (Link.face rev (Link.face (s i) ((joined E (restore E B)) i))).val

def entry (s : R → Bool) (rev : Bool) (B : SiteFrame E K) (j : A.Position)
    (x y : A.Vec j) :=
  (Link.face rev (Link.face (s j.1) (B (A.site j)))).val x y

omit [Fintype R] [DecidableEq R] in
theorem acts_entry (s : R → Bool) (rev : Bool) (B : SiteFrame E K)
    (i : R) (x y : A.Word) :
    acts s rev B i (A.row x i) (A.row y i) =
    ∏ j, A.entry s rev B ⟨i,j⟩ (x ⟨i,j⟩) (y ⟨i,j⟩) := by
  let Q := restore E B i
  have h (r : Bool) :
      Fiber.entry ((E i).joint Q) r (A.row x i) (A.row y i) =
      ∏ j, Fiber.entry (B (A.site ⟨i,j⟩)) r (x ⟨i,j⟩) (y ⟨i,j⟩) := by
    have e : Fiber.entry ((E i).joint Q) r (A.row x i) (A.row y i) =
        ∏ j, Fiber.entry (Q (A.block i) j) r (x ⟨i,j⟩).val (y ⟨i,j⟩).val := by
      cases r
      · exact Sum.same (E i).cover (fun b => (Axes.together (Q b)).val) (A.block i) _ _
      exact Sum.same (E i).cover (fun b => (Axes.together (Q b)).inv) (A.block i) _ _
    rw [e]
    exact prod_congr rfl fun j _ =>
      Tag.entry_assemble ((E i).mark (A.block i) j)
        (fun t => B ⟨i,A.block i,j,t⟩) _ r (x ⟨i,j⟩) (y ⟨i,j⟩)
  unfold acts entry
  cases he : s i <;> cases rev <;> simp only [he]
  · exact h false
  · exact h true
  · exact h true
  · exact h false

omit [DecidableEq R] in
theorem acts_kernel (s : R → Bool) (rev : Bool) (B : SiteFrame E K) (x y : A.Word) :
    Local.kernel (acts s rev B) (A.row x) (A.row y) =
      ∏ j, A.entry s rev B j (x j) (y j) := by
  simp only [Local.kernel,A.acts_entry,Fintype.prod_sigma]


end Fine


end Physical

end Holant.Channel.Filtration