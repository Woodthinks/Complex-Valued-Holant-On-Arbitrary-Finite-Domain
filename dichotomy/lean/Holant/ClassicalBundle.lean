import Holant.ClassicalCut

/-!
# Bundles of physical positions

A bundle is a finite coordinate system for the configurations on a
specified set of positions. One can use products with any association
while the rank of a marginal depends only on the underlying set.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

namespace Change

variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} {s t u : Finset I}

abbrev Config {I : Type} (D : I → Type) := (i : I) → D i

abbrev Slice {I : Type} (D : I → Type) (s : Finset I) :=
  (i : s) → D i

structure Bundle {I : Type} (D : I → Type) (s : Finset I) (X : Type) where
  read : Config D → X
  onto : Function.Surjective read
  eq : ∀ a b, read a = read b ↔ ∀ i ∈ s, a i = b i

namespace Bundle

def equiv (A : Bundle D s X) (B : Bundle D s Y) : X ≃ Y where
  toFun x := B.read (Function.surjInv A.onto x)
  invFun y := A.read (Function.surjInv B.onto y)
  left_inv x := by
    refine Eq.trans ?_ (Function.surjInv_eq A.onto x)
    rw [A.eq,← B.eq]
    exact Function.surjInv_eq B.onto _
  right_inv y := by
    refine Eq.trans ?_ (Function.surjInv_eq B.onto y)
    rw [B.eq,← A.eq]
    exact Function.surjInv_eq A.onto _

omit [Fintype I] [DecidableEq I] in
theorem equiv_read (A : Bundle D s X) (B : Bundle D s Y) (a : Config D) :
    A.equiv B (A.read a) = B.read a := by
  change B.read _ = _
  rw [B.eq,← A.eq]
  exact Function.surjInv_eq A.onto _

def view (D : I → Type) [∀ i, Nonempty (D i)] (s : Finset I) :
    Bundle D s (Slice D s) where
  read a i := a i
  onto x := by
    classical
    refine ⟨fun i => if h : i ∈ s then x ⟨i,h⟩ else Classical.arbitrary _,?_⟩
    funext i
    simp only [dite_eq_left i.property]
  eq a b :=
    ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h _ i.property⟩

def one (D : I → Type) [∀ i, Nonempty (D i)] (i : I) : Bundle D {i} (D i) where
  read a := a i
  onto x := by
    classical
    refine ⟨Function.update (fun _ => Classical.arbitrary _) i x,?_⟩
    simp only [Function.update_self]
  eq a b := by simp

def pair (A : Bundle D s X) (B : Bundle D t Y) (hd : Disjoint s t) (hu : u = s ∪ t) :
    Bundle D u (X × Y) where
  read a := (A.read a,B.read a)
  onto := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := A.onto x
    obtain ⟨b,rfl⟩ := B.onto y
    refine ⟨fun i => if i ∈ s then a i else b i, Prod.ext ?_ ?_⟩
    · exact (A.eq _ _).mpr fun i hi => ite_eq_left hi
    · exact (B.eq _ _).mpr fun i hi => ite_eq_right (Finset.disjoint_right.mp hd hi)
  eq a b := by
    simp only [Prod.mk.injEq,A.eq,B.eq,hu,Finset.mem_union]
    exact ⟨fun h i hi => hi.elim (h.1 i) (h.2 i),fun h =>
      ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩⟩

def add [∀ i, Nonempty (D i)] (i : I) (A : Bundle D s X) (h : i ∉ s) :
    Bundle D (insert i s) (D i × X) :=
  (one D i).pair A (by simpa using h) (by simp)

def split (A : Bundle D s X) (B : Bundle D t Y) (h : t = sᶜ) :
    Config D ≃ X × Y :=
  Equiv.ofBijective (fun a => (A.read a,B.read a)) (by
    constructor
    · intro a b he
      have hs := (A.eq _ _).mp (congrArg Prod.fst he)
      have ht := (B.eq _ _).mp (congrArg Prod.snd he)
      funext i
      by_cases hi : i ∈ s
      · exact hs _ hi
      exact ht _ (by simp [h,hi])
    · exact (A.pair B (by rw [h]; exact disjoint_compl_right) rfl).onto)

theorem read_split (A : Bundle D s X) (B : Bundle D t Y) (h : t = sᶜ) (x : X) (y : Y) :
    A.read ((A.split B h).symm (x,y)) = x ∧ B.read ((A.split B h).symm (x,y)) = y :=
  Prod.mk.inj ((A.split B h).apply_symm_apply _)

end Bundle

end Change

end Holant.Pauli

