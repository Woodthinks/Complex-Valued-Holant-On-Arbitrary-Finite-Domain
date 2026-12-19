import Holant.ClassicalExtraction

/-!
# Assembling dependent physical positions

Each logical position has its own alphabet and placement. The port
bijections below permit any ordering and bracketing of a retained set
of positions, with the complementary positions left available to trace.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed

namespace Assembly

variable {C D X Y I : Type} [Fintype I] [DecidableEq I]
  {B : I → Type} {s t u : Finset I} {j : I}
  (P : ∀ i, Placement C D (B i))

def ports (s : Finset I) : Bundle C where
  port c := Σ i : s, (P i).bundle.port c

def pick {U : Bundle C} (p : Bundle.Match (ports P s) U)
    (x : State U D) (i : I) (hi : i ∈ s) : State (P i).bundle D :=
  fun c a => x c (p c ⟨⟨i,hi⟩,a⟩)

structure Layout (M : Change.Bundle B s X) (Q : Placement C D X) where
  slots : Bundle.Match (ports P s) Q.bundle
  read : ∀ (x y : State Q.bundle D) (a : Change.Config B),
    (∀ i (hi : i ∈ s), a i = (P i).view (pick P slots x i hi) (pick P slots y i hi)) →
    M.read a = Q.view x y

def separate (hd : Disjoint s t) (hu : u = s ∪ t) (c : C) :
    (ports P u).port c ≃ (ports P s).port c ⊕ (ports P t).port c where
  toFun p := if h : p.1.val ∈ s then .inl ⟨⟨p.1.val,h⟩,p.2⟩
    else .inr ⟨⟨p.1.val,(Finset.mem_union.mp (hu ▸ p.1.property)).resolve_left h⟩,p.2⟩
  invFun := Sum.elim
    (fun p => ⟨⟨p.1.val,by rw [hu]; exact Finset.mem_union_left _ p.1.property⟩,p.2⟩)
    (fun p => ⟨⟨p.1.val,by rw [hu]; exact Finset.mem_union_right _ p.1.property⟩,p.2⟩)
  left_inv p := by
    dsimp only
    split <;> rfl
  right_inv := by
    rintro (p|p)
    · simp [Sum.elim,p.1.property]
      rfl
    simp [Sum.elim,Finset.disjoint_right.mp hd p.1.property]
    rfl

namespace Layout

variable {P} {M : Change.Bundle B s X} {N : Change.Bundle B t Y}
  {Q : Placement C D X} {R : Placement C D Y}

def joined (L : Layout P M Q) (K : Layout P N R) (hd : Disjoint s t) (hu : u = s ∪ t) :
    Bundle.Match (ports P u) (Q.pair R).bundle :=
  fun c => (separate P hd hu c).trans (Equiv.sumCongr (L.slots c) (K.slots c))

def pair (L : Layout P M Q) (K : Layout P N R) (hd : Disjoint s t) (hu : u = s ∪ t) :
    Layout P (M.pair N hd hu) (Q.pair R) where
  slots := L.joined K hd hu
  read x y a ha := by
    let l := Bundle.separate Q.bundle R.bundle D
    have hL (z : State (Q.pair R).bundle D) (i : I) (hi : i ∈ s) (h : i ∈ u) :
        pick P (L.joined K hd hu) z i h = pick P L.slots (l z).1 i hi := by
      funext c p
      change z c ((Equiv.sumCongr (L.slots c) (K.slots c)) (separate P hd hu c ⟨⟨i,h⟩,p⟩)) = _
      have he : separate P hd hu c ⟨⟨i,h⟩,p⟩ = Sum.inl ⟨⟨i,hi⟩,p⟩ := by
        simp [separate,hi]
      rw [he]
      rfl
    have hR (z : State (Q.pair R).bundle D) (i : I) (hi : i ∈ t) (h : i ∈ u) :
        pick P (L.joined K hd hu) z i h = pick P K.slots (l z).2 i hi := by
      funext c p
      change z c ((Equiv.sumCongr (L.slots c) (K.slots c)) (separate P hd hu c ⟨⟨i,h⟩,p⟩)) = _
      have he : separate P hd hu c ⟨⟨i,h⟩,p⟩ = Sum.inr ⟨⟨i,hi⟩,p⟩ := by
        simp [separate,Finset.disjoint_right.mp hd hi]
      rw [he]
      rfl
    refine Prod.ext (L.read (l x).1 (l y).1 a ?_) (K.read (l x).2 (l y).2 a ?_)
    · intro i hi
      have h : i ∈ u := by rw [hu]; exact Finset.mem_union_left _ hi
      rw [ha i h,hL x i hi,hL y i hi]
    intro i hi
    have h : i ∈ u := by rw [hu]; exact Finset.mem_union_right _ hi
    rw [ha i h,hR x i hi,hR y i hi]

end Layout

def atOne (j : I) (c : C) : (ports P {j}).port c ≃ (P j).bundle.port c :=
  (Equiv.ofBijective (fun p : (P j).bundle.port c =>
    (⟨⟨j,Finset.mem_singleton_self j⟩,p⟩ : (ports P {j}).port c)) (by
      constructor
      · intro p q h
        exact eq_of_heq (Sigma.mk.inj h).2
      · rintro ⟨⟨i,hi⟩,p⟩
        obtain rfl : i = j := Finset.mem_singleton.mp hi
        exact ⟨p,rfl⟩)).symm

def coordinate (s : Finset I) : State (ports P s) D ≃ Change.Slice B s where
  toFun x i := (P i).basis (fun c p => x c ⟨i,p⟩)
  invFun y c p := (P p.1).basis.symm (y p.1) c p.2
  left_inv x := by
    funext c p
    simp
    rfl
  right_inv y := by
    funext i
    exact (P i).basis.apply_symm_apply (y i)

def space (s : Finset I) : Placement C D (Change.Slice B s) where
  bundle := ports P s
  sign c p := (P p.1).sign c p.2
  basis := coordinate P s

variable [∀ i, Nonempty (B i)]

def view (s : Finset I) : Layout P (Change.Bundle.view B s) (space P s) where
  slots _ := Equiv.refl _
  read _ _ _ ha := funext fun i => ha _ i.property

def single (j : I) : Layout P (Change.Bundle.one B j) (P j) where
  slots := atOne P j
  read x y a ha := by
    have he (z : State (P j).bundle D) :
        pick P (atOne P j) z j (Finset.mem_singleton_self j) = z := by
      funext c p
      have hm : atOne P j c ⟨⟨j,Finset.mem_singleton_self j⟩,p⟩ = p :=
        (atOne P j c).apply_symm_apply p
      exact congrArg (z c) hm
    have hh := ha j (Finset.mem_singleton_self j)
    rw [he,he] at hh
    exact hh


end Assembly

end Holant.Pauli

