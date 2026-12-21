import Framework.SystemBinary

/-! Lifting a transpose-stable scalar-saturated monoid to all finite boundaries by disjoint paths and arbitrary scalar factors. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
noncomputable section
namespace Holant.Framework.Systems
open Matrix Paths

variable {D A B : Type} [Fintype D] [DecidableEq D] {S : Family D}

theorem even_size [Fintype A] {C : Set A} {f : Table D A} (t : Tile S C f) :
    Even C.ncard := by
  induction t with
  | const _ => rw [Set.ncard_empty];exact ⟨0,rfl⟩
  | @link C f i j M d u v m t h =>
    rw [Set.ncard_insert_of_notMem (show i ∉ insert j C by simp [d,u]),
      Set.ncard_insert_of_notMem v]
    obtain ⟨k,e⟩ := h
    exact ⟨k+1,by omega⟩

theorem sums {f : Table D A} {g : Table D B} (p : Tile S Set.univ f)
    (q : Tile S Set.univ g) : Tile S Set.univ (product f g) := by
  have a := p.rename (Sum.inl_injective (β := B))
  have b := q.rename (Sum.inr_injective (α := A))
  rw [Set.image_univ] at a b
  rw [← Set.range_inl_union_range_inr]
  exact a.times b (Set.disjoint_range_iff.mpr fun _ _ => Sum.inl_ne_inr)

variable (R : Projective D)

def lift : System D where
  val A _ := {f | f=0 ∨ Tile R.val (Set.univ : Set A) f}
  property := by
    constructor
    · exact fun _ _ => .inl rfl
    · right
      rw [show (Set.univ : Set Empty)=∅ by ext x; exact x.elim]
      exact .const 1
    · right
      rw [show (Set.univ : Set Bool)={false,true} by ext i; cases i <;> simp]
      exact Tile.pair (by decide) R.val.one_mem
    · rintro A _ f c (rfl|t)
      · left;exact smul_zero _
      exact .inr (t.scale c)
    · rintro A B _ _ e f (rfl|t)
      · left;rfl
      exact .inr (t.change e)
    · rintro A B _ _ f g (rfl|p) (rfl|q)
      · left;ext;simp [product]
      · left;ext;simp [product]
      · left;ext;simp [product]
      exact .inr (sums p q)
    rintro B _ f (rfl|p)
    · left;ext;simp [contract]
    exact .inr (p.contract R.property.1)

theorem lift_even : EvenOnly (lift R) := by
  rintro A _ ⟨n,k⟩ f (p|t)
  · exact p
  have h := even_size t
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at h
  obtain ⟨j,m⟩ := h
  omega

theorem image : project (lift R)=R := by
  apply Subtype.ext
  apply le_antisymm
  · intro M p
    change toTable M=0 ∨ Tile R.val Set.univ (toTable M) at p
    change M ∈ R.val
    rw [← R.property.2]
    rcases p with p|p
    · refine ⟨1,R.val.one_mem,0,?_⟩
      rw [zero_smul]
      ext i j
      exact congrFun p (fun c => if c then j else i)
    obtain ⟨N,m,b,e⟩ := p.binary R.property.1
    refine ⟨N,m,b,?_⟩
    ext i j
    exact e (fun c => if c then j else i)
  intro M p
  change toTable M=0 ∨ Tile R.val Set.univ (toTable M)
  rw [show (Set.univ : Set Bool)={false,true} by ext i; cases i <;> simp]
  exact .inr (Tile.pair (by decide) p)

end Holant.Framework.Systems
